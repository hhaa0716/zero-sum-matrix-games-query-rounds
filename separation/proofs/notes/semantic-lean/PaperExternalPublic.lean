import PaperExternal

/-!
Public interface of Lemma 7. Section 3 restricts the screen's view. We
therefore project away the internal planner, its requests, the weight
state, and the screen's auxiliary sample. The rule receives the retained
sets, the played pairs and their original payoffs, and its own history.
Its decisions are interpreted by a causal rational-input program with a
variable stopping time. Charges below count distinct addresses.
-/
namespace Review.Scan.OpenRule
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Review.Engine Bandit Filter
open scoped Classical
noncomputable section
variable {n K N T j m r : ℕ} {W α : ℝ} {G Ω Y : Type}

/-- Retained sets before the stage and after the designated admissions. -/
structure PublicView (n K : ℕ) where
  before : Team n
  plays : Path n K
  payoff : Fin K → ℚ
  retained : Team n

structure PublicRecord (Y : Type) (n K : ℕ) where
  view : PublicView n K
  own : RawLog n
  action : Decision Y n
  after : Team n

def projectView (D : Team n) (x : Page n K) (o : Observation n T K W) : PublicView n K :=
  ⟨x.I.S, o.y.f, fun i => o.replies (o.y.f i),
    x.I.S ∪ D.filter (fun i => 1 < add (x.r i) (o.z i))⟩

def publicRecord (D : Team n) (e : Frame Y n T K W) : PublicRecord Y n K :=
  ⟨projectView D e.prior e.obs, e.own, e.action, e.post.I.S⟩

/-- An arbitrary bounded-batch policy at each public history. The history
is reverse chronological. The fixed private tape may parameterize both
functions and the initial state. -/
structure PublicRule (Y : Type) (n K r : ℕ) where
  halt : Y → List (PublicRecord Y n K) → ℕ → Team n → Bool
  respond : Y → List (PublicRecord Y n K) → ℕ → PublicView n K →
    RawPolicy n r (Decision Y n)

def PublicRule.compile (Q : PublicRule Y n K r) (T : ℕ) (W : ℝ) (D : Team n) :
    Program Y n T K W r where
  halt y t x := Q.halt y.state (y.history.map (publicRecord D)) t x.I.S
  respond y t x o :=
    (Q.respond y.state (y.history.map (publicRecord D)) t (projectView D x o)).script

/-- At each actual history the answers to the played pairs are exact,
the outside rule runs through its prescribed stopping batch, and both
the output and the complete raw query log are those of that very rule. -/
def follows (Q : PublicRule Y n K r) (D : Team n) (A : Board n) :
    Y → List (PublicRecord Y n K) → List (Frame Y n T K W) → Prop
  | _, _, [] => True
  | y, past, e :: L =>
    let v := projectView D e.prior e.obs
    let q := Q.respond y past e.t v
    Q.halt y past e.t v.before = false ∧
    (∀ i, v.payoff i = A (v.plays i)) ∧
    e.action = q.out A ∧
    e.own = (List.range' 0 (q.stop A)).map (fun j => (q.ask A j, mask (q.ask A j) A)) ∧
    e.post.I.S = v.retained ∪ e.action.propose ∧
    (e.action.stop = true ∨ e.overflow = true → L = []) ∧
    follows Q D A e.action.state (publicRecord D e :: past) L

/-- Addresses actually queried, with duplicates removed across all batches. -/
def addresses : RawLog n → Finset (Cell n)
  | [] => ∅
  | q :: L => q.1 ∪ addresses L

theorem mem_addresses_iff (i : Cell n) (L : RawLog n) :
    i ∈ addresses L ↔ ∃ q ∈ L, i ∈ q.1 := by
  induction L with
  | nil => simp [addresses]
  | cons q L ih => simp [addresses, ih]

theorem addresses_append (L R : RawLog n) :
    addresses (L ++ R) = addresses L ∪ addresses R := by
  induction L with
  | nil => simp [addresses]
  | cons q L ih => simp [addresses, ih, union_assoc]

theorem addresses_le (L : RawLog n) : (addresses L).card ≤ rawCharge L := by
  induction L with
  | nil => simp [addresses, rawCharge]
  | cons q L ih =>
    rw [addresses]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

def distinctOwn (L : List (Frame Y n T K W)) : ℕ :=
  (addresses (L.flatMap fun e => e.own)).card

def internalLog (L : List (Frame Y n T K W)) (D : Team n) : RawLog n :=
  L.flatMap fun e => e.obs.stage ++ [(e.obs.batch D, e.obs.replies)]

theorem split_log (L : List (Frame Y n T K W)) (D : Team n) :
    addresses (L.flatMap fun e => e.raw D) =
      addresses (internalLog L D) ∪ addresses (L.flatMap fun e => e.own) ∧
    rawCharge (L.flatMap fun e => e.raw D) = rawCharge (internalLog L D) + externalCharge L := by
  induction L with
  | nil => simp [addresses, internalLog, rawCharge, externalCharge]
  | cons e L ih =>
    obtain ⟨ha, hq⟩ := ih
    constructor
    · rw [List.flatMap_cons, addresses_append, ha]
      simp only [Frame.raw, internalLog, List.flatMap_cons, addresses_append,
        addresses, union_empty]
      ext i
      simp only [mem_union]
      tauto
    · simp only [internalLog, externalCharge, rawCharge, List.flatMap_cons, Frame.raw,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil] at hq ⊢
      omega

/-- The outside rule pays only once per distinct address across the entire
execution. Overlap with the stage and common batch may reduce the cost. -/
theorem spent_distinct (j N r : ℕ) (D : Team n) (L : List (Frame Y n T K W))
    (h : L.length ≤ j) (hc : ∀ e ∈ L, e.checked N r D) :
    ((addresses (L.flatMap fun e => e.raw D)).card : ℝ) ≤
    j * (Engine.stageCost n T K (2*N) + K) + designatedCharge L D + distinctOwn L := by
  obtain ⟨ha, hq⟩ := split_log L D
  have paid := (spent_of_checked j N r D L h hc).queries
  rw [hq, Nat.cast_add] at paid
  rw [ha]
  have bound : (addresses (internalLog L D) ∪ addresses (L.flatMap fun e => e.own)).card ≤
      rawCharge (internalLog L D) + distinctOwn L :=
    (card_union_le _ _).trans (Nat.add_le_add_right (addresses_le _) _)
  apply (Nat.cast_le (α:=ℝ) |>.mpr bound).trans
  rw [Nat.cast_add]
  exact add_le_add (le_of_add_le_add_right paid) le_rfl

#check mem_addresses_iff
#check spent_distinct
#print axioms mem_addresses_iff
#print axioms spent_distinct

variable [NeZero n] [Fintype G] {C : chooser n T K N} (c : Coins C G)
  (Q : PublicRule Y n K r) (D u : Team n) (A : Board n)

theorem journey_follows (j t : ℕ) (x : Page n K) (y : Memory Y n T K W)
    (z : Roll G j T K W) :
    follows Q D A y.state (y.history.map (publicRecord D))
      (journey c (Q.compile T W D) D A j t x y z) := by
  induction j generalizing t x y with
  | zero => simp [journey, follows]
  | succ j ih =>
    rw [journey]
    split
    next h =>
      let P := tool (c.pick t x.I h.1 (z 0).1)
      let b := (z 0).2
      let e := perform N (Q.compile T W D) D A t x y P b
      let q := Q.respond y.state (y.history.map (publicRecord D)) t
        (projectView D x (observe D P b A))
      have hh := h.2
      simp only [Program.halted, Bool.or_eq_false_iff] at hh
      change follows Q D A y.state (y.history.map (publicRecord D))
        (e :: journey c (Q.compile T W D) D A j (t+1) e.post (y.push e) (Fin.tail z))
      simp only [follows]
      refine ⟨hh.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [e, perform, projectView]
        exact observe_pairs D P b A
      · simp only [e, perform, PublicRule.compile]
        exact (q.script_correct A).1
      · simp only [e, perform, PublicRule.compile]
        exact (q.script_correct A).2
      · rfl
      swap
      · exact ih (t+1) e.post (y.push e) (Fin.tail z)
      intro stop
      have stopped : (y.push e).stopped = true := Bool.or_eq_true_iff.mpr stop
      change journey c (Q.compile T W D) D A j (t+1) e.post (y.push e) (Fin.tail z) = []
      cases j with
      | zero => rfl
      | succ j => simp [journey, Program.halted, stopped]
    next => simp [follows]

#check journey_follows
#print axioms journey_follows

/-- Fix all randomness before receiving the board. -/
def publicTree (y : Y) (z : Roll G T T K W) :=
  jointTree c (Q.compile T W D) D T 0 (fresh u K) ⟨y, false, []⟩ z

theorem publicTree_exec (y : Y) (z : Roll G T T K W) :
    (publicTree c Q D u y z).exec A = fullRun c (Q.compile T W D) D u A y z :=
  (jointTree_correct c (Q.compile T W D) D A T 0 (fresh u K) ⟨y, false, []⟩ z).1

/-- Lemma 7 with the restricted public information of Section 3.
The event uses the actual output of the composite decision tree.
The charge for the outside rule is the number of distinct cells it reads,
even when a cell occurs in several stages. -/
theorem lemma7_public (hu : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α) ≤ s → s < 1 →
      let T := time s
      let W := Fine.W n T
      let K := Engine.size n T
      let m := ⌈quota n⌉₊
      ∃ (C : chooser n T K (limit n)) (G : Type) (_ : Fintype G) (c : Coins C G),
      Prob (insideLaw c W T) ∧ Prob (tuple m (lawLabel n)) ∧
      ∀ (D init : Team n), init.card ≤ 2*⌈(n:ℝ)^(1-(1/2-α)/2)⌉₊ →
      ∀ (Ω Y : Type) [Fintype Ω] (μ : Ω → ℝ), Prob μ →
      ∀ (r : ℕ) (Q : Ω → PublicRule Y n K r) (y : Ω → (Fin m → Label n) → Y),
        (∀ (w : Ω) (b : Fin m → Label n) (z : Roll G T T K W) (A : Board n),
          let p := publicTree c (Q w) D (addSeed init b) (y w b) z
          let L := p.exec A
          p.trace A = L.flatMap (fun e => e.raw D) ∧
          follows (Q w) D A (y w b) [] L ∧
          (∀ e ∈ L, e.checked (limit n) r D) ∧
          Spent T (limit n) r D L ∧
          (designatedCharge L D : ℝ) ≤ 257*D.card*T^2*log W ∧
          ((addresses (p.trace A)).card : ℝ) ≤
            T * (Engine.stageCost n T K (2*limit n) + K) + designatedCharge L D + distinctOwn L) ∧
        ∀ (A : Board n), (∀ i, A i ∈ Set.Icc (0:ℚ) 1) →
        E μ (fun w => E (tuple m (lawLabel n)) (fun b =>
          E (insideLaw c W T) (fun z =>
            mark (¬ everyPrefix D (addSeed init b) A (∅, fun _ => 0)
              ((publicTree c (Q w) D (addSeed init b) (y w b) z).exec A))))) ≤ 4100/log n := by
  filter_upwards [lemma7_external hu] with n h
  intro nz s hs su T W K m
  obtain ⟨C, G, fg, c, pc, ps, good⟩ := h s hs su
  refine ⟨C, G, fg, c, pc, ps, ?_⟩
  intro D init small Ω Y _ μ hμ r Q y
  obtain ⟨account, risk⟩ := good D init small Ω Y μ hμ r
    (fun w => (Q w).compile T W D) y
  constructor
  · intro w b z A
    obtain ⟨⟨out, log⟩, spend, cap, check⟩ := account A w b z
    dsimp only
    rw [publicTree_exec]
    refine ⟨log, journey_follows c (Q w) D A T 0 (fresh (addSeed init b) K)
      ⟨y w b, false, []⟩ z, check, spend, cap, ?_⟩
    unfold publicTree
    rw [log]
    exact spent_distinct T (limit n) r D _ (journey_checked c ((Q w).compile T W D)
      D A T 0 (fresh (addSeed init b) K) ⟨y w b, false, []⟩ z).1 check
  · intro A ha
    refine le_trans (le_of_eq ?_) (risk A ha)
    apply congrArg (E μ)
    funext w
    apply congrArg (E (tuple m (lawLabel n)))
    funext b
    apply congrArg (E (insideLaw c W T))
    funext z
    rw [publicTree_exec]

#check publicTree
#check lemma7_public
#print axioms lemma7_public

end
end Review.Scan.OpenRule

