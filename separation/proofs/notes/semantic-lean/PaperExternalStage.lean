import PaperExternalRaw

/-!
Lemma 7, single-stage implementation. The main plan runs on answers rounded
as they arrive. In a single subsequent batch we request both the designated
sample and the raw paired payoffs. The latter are charged separately.
The outside program sees this batch and the history, and may issue its own
adaptive queries. Its proposals are merged even on a stopping step.
-/
namespace Review.Scan.OpenRule
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Review.Engine Bandit Filter
open scoped Classical
noncomputable section
variable {n K N T j m r : ℕ} {W α : ℝ} {G Ω Y : Type}

abbrev RawLog (n : ℕ) := List (Finset (Cell n) × Board n)

/-- The second batch here is one common list, not one list per label. -/
structure Observation (n T K : ℕ) (W : ℝ) where
  plan : Model n T K
  stage : RawLog n
  y : Result n K
  b : Draw T K W
  replies : Board n
  z : Label n → ℝ

def Observation.screen (o : Observation n T K W) (D : Team n) :=
  visited (o.y.f ∘ o.b) D

def Observation.paired (o : Observation n T K W) := univ.image o.y.f

def Observation.batch (o : Observation n T K W) (D : Team n) :=
  o.screen D ∪ o.paired

def observe (D : Team n) (P : Model n T K) (b : Draw T K W) (A : Board n) :
    Observation n T K W :=
  let y := (realize P).exec A
  let d := visited (y.f ∘ b) D ∪ univ.image y.f
  let a := mask d A
  ⟨P, (realize P).trace A, y, b, a, estimate D y b (grid T a)⟩

theorem observe_z (D : Team n) (P : Model n T K) (b : Draw T K W) (A : Board n) :
    (observe D P b A).z = (read D (P.out (grid T A)) b).out (grid T A) := by
  simp only [observe, realize_exec]
  apply (read D (P.out (grid T A)) b (J:=T)).obs
  intro t _ i hi
  change i ∈ visited ((P.out (grid T A)).f ∘ b) D at hi
  simp [board, grid, mask, hi]

/-- The entire paired sample is available from the same round. -/
theorem observe_pairs (D : Team n) (P : Model n T K) (b : Draw T K W) (A : Board n)
    (k : Fin K) :
    (observe D P b A).replies ((observe D P b A).y.f k) = A ((observe D P b A).y.f k) := by
  simp only [observe, mask]
  exact if_pos (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))

structure Decision (Y : Type) (n : ℕ) where
  state : Y
  propose : Team n
  stop : Bool

/-- One completed stage. Store the result of checking both side caps even
at the last stage or a voluntary halt. -/
structure Frame (Y : Type) (n T K : ℕ) (W : ℝ) where
  t : ℕ
  prior : Page n K
  obs : Observation n T K W
  own : RawLog n
  action : Decision Y n
  post : Page n K
  overflow : Bool

structure Memory (Y : Type) (n T K : ℕ) (W : ℝ) where
  state : Y
  stopped : Bool
  history : List (Frame Y n T K W)

def Memory.push (_y : Memory Y n T K W) (e : Frame Y n T K W) : Memory Y n T K W :=
  ⟨e.action.state, e.action.stop || e.overflow, e :: _y.history⟩

/-- Fixing an external tape gives one such program. The history is in
reverse chronological order. No board or unspent internal coins are inputs. -/
structure Program (Y : Type) (n T K : ℕ) (W : ℝ) (r : ℕ) where
  halt : Memory Y n T K W → ℕ → Page n K → Bool
  respond : Memory Y n T K W → ℕ → Page n K → Observation n T K W →
    Script n (Decision Y n) r

def Program.halted (R : Program Y n T K W r) (y : Memory Y n T K W) (t : ℕ)
    (x : Page n K) := y.stopped || R.halt y t x

def perform (N : ℕ) (R : Program Y n T K W r) (D : Team n) (A : Board n)
    (t : ℕ) (x : Page n K) (y : Memory Y n T K W) (P : Model n T K)
    (b : Draw T K W) : Frame Y n T K W :=
  let o := observe D P b A
  let p := R.respond y t x o
  let a := p.exec A
  let v := append D t x o.y o.z a.propose
  ⟨t, x, o, p.trace A, a, v, decide (¬ fits N v.I.S)⟩

/-- This adapter is used exclusively for analysis. It never supplies A to
the external continuation. -/
def adapter (N : ℕ) (R : Program Y n T K W r) (D : Team n) (A : Board n) :
    External (Memory Y n T K W) n T K W where
  halt := R.halted
  extend y t x P b :=
    let e := perform N R D A t x y P b
    (y.push e, e.action.propose)

variable (N) (R : Program Y n T K W r) (D : Team n) (A B : Board n) (t : ℕ)
  (x : Page n K) (y : Memory Y n T K W) (P : Model n T K) (b : Draw T K W)

theorem perform_post :
    (perform N R D A t x y P b).post =
      plus D t x P b (grid T A) (perform N R D A t x y P b).action.propose := by
  change append D t x (realize P |>.exec A) (observe D P b A).z _ = _
  rw [observe_z, realize_exec]
  rfl

def Frame.raw (e : Frame Y n T K W) (D : Team n) : RawLog n :=
  e.obs.stage ++ (e.obs.batch D, e.obs.replies) :: e.own

/-- If two inputs agree on all requests actually made on the first, even
the full external state and transcript after this stage agree. -/
theorem perform_visible
    (h : ∀ q ∈ (perform N R D A t x y P b).raw D, ∀ i ∈ q.1, A i = B i) :
    perform N R D A t x y P b = perform N R D B t x y P b := by
  have old : ∀ q ∈ (realize P).trace A, ∀ i ∈ q.1, A i = B i :=
    fun q hq => h q (List.mem_append_left _ hq)
  have both : ∀ i ∈ (observe D P b A).batch D, A i = B i :=
    h _ (List.mem_append_right _ List.mem_cons_self)
  have own : ∀ q ∈ (R.respond y t x (observe D P b A)).trace A, ∀ i ∈ q.1, A i = B i :=
    fun q hq => h q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
  obtain ⟨u, v⟩ := (realize P).visible A B old
  have common : mask ((observe D P b A).batch D) A = mask ((observe D P b A).batch D) B := by
    funext i
    simp only [mask]
    split
    · exact both _ ‹_›
    · rfl
  have same : observe D P b A = observe D P b B := by
    simp only [Observation.batch, Observation.screen, Observation.paired, observe] at common
    simp only [observe, ← u, ← v, common]
  obtain ⟨l, a⟩ := (R.respond y t x (observe D P b A)).visible A B own
  simp only [perform, ← same, l, a]

def Frame.checked (e : Frame Y n T K W) (N r : ℕ) (D : Team n) : Prop :=
  e.post = append D e.t e.prior e.obs.y e.obs.z e.action.propose ∧
  e.overflow = decide (¬ fits N e.post.I.S) ∧
  e.prior.I.S ⊆ e.post.I.S ∧ e.action.propose ⊆ e.post.I.S ∧ tagged D e.post ⊆ e.post.I.S ∧
  e.obs.stage.length ≤ 4096 ∧
  (rawCharge e.obs.stage : ℝ) ≤ Engine.stageCost n T K (2*N) ∧
  (e.obs.screen D).card ≤ samples W T * D.card ∧ e.obs.paired.card ≤ K ∧
  (e.obs.batch D).card ≤ (e.obs.screen D).card + e.obs.paired.card ∧
  e.own.length ≤ r

theorem perform_checked (g : Ticket T K t N x.I) :
    (perform N R D A t x y (tool g) b).checked N r D := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, (realize (tool g)).length_le _, ?_, visited_card _ D,
    ?_, card_union_le _ _, Script.length_le _ _⟩
  · exact fun i h => mem_union_left _ (mem_union_left _ h)
  · exact fun i h => mem_union_right _ h
  · exact fun i h => mem_union_left _ (mem_union_right _ h)
  · change (rawCharge ((realize (tool g)).trace A) : ℝ) ≤ _
    rw [realize_charge]
    exact (bills D g b (grid T A)).1 _
  · exact card_image_le.trans (by simp)

#check perform_checked
#check perform_visible
#print axioms perform_checked
#print axioms perform_visible
#print axioms perform_post
#print axioms observe_pairs

end
end Review.Scan.OpenRule

