import SingleLog.Protocol

/-! The alternating rectangle and support-line schedule. Local computation
receives only the entries from its just-completed batch, plus its stored
state. The last rectangle is decoded without scanning its support. -/
namespace Paper01.SingleLog.RectangleRun
open Finset Paper01.Adaptive Paper01.Upper.CausalCompiler
open BinaryReduction.CrossOracleCompiler BinaryReduction.CrossExplicitCompiler

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Table (n : ℕ) := Cell n → ℚ

/-- The tape, including the initial sample, can be fixed before instantiation.
The stage state may retain the entire preceding transcript. -/
structure Algorithm (n : ℕ) (S D Y : Type) where
  initial : S
  rows : S → Finset (Fin n)
  cols : S → Finset (Fin n)
  compute : S → Table n → D
  rowSupport : D → Finset (Fin n)
  colSupport : D → Finset (Fin n)
  advance : S → D → Table n → S
  output : S → D → Y
  defaultOutput : Y

namespace Algorithm
variable {n : ℕ} {S D Y : Type} (F : Algorithm n S D Y)

def rectangle (s : S) := F.rows s ×ˢ F.cols s
def lines (d : D) : Finset (Cell n) :=
  (F.rowSupport d ×ˢ univ) ∪ (univ ×ˢ F.colSupport d)

def mask (cells : Finset (Cell n)) (A : Table n) : Table n :=
  fun c => if c ∈ cells then A c else 0

def moves (s : S) (A : Table n) : D := F.compute s (mask (F.rectangle s) A)

def stage (A : Table n) : ℕ → S
  | 0 => F.initial
  | t+1 => let s := stage A t
           let d := F.moves s A
           F.advance s d (mask (F.lines d) A)

def queries : S ⊕ (S × D) → Finset (Cell n)
  | .inl s => F.rectangle s
  | .inr p => F.lines p.2

def step (A : Table n) : S ⊕ (S × D) → S ⊕ (S × D)
  | .inl s => .inr (s, F.moves s A)
  | .inr (s,d) => .inl (F.advance s d (mask (F.lines d) A))

def position (A : Table n) : ℕ → S ⊕ (S × D)
  | 0 => .inl F.initial
  | b+1 => F.step A (position A b)

def batch (A : Table n) (b : ℕ) := F.queries (F.position A b)

def answer (b : ℕ) (A : Table n) : Y :=
  match F.position A b with
  | .inl _ => F.defaultOutput
  | .inr (s,d) => F.output s d

private theorem mask_ext {cells : Finset (Cell n)} {A B : Table n}
    (h : ∀ c ∈ cells, A c = B c) : mask cells A = mask cells B := by
  funext c
  by_cases hc : c ∈ cells <;> simp [mask, hc, h]

private theorem step_ext (x : S ⊕ (S × D)) (A B : Table n)
    (h : ∀ c ∈ F.queries x, A c = B c) : F.step A x = F.step B x := by
  cases x with
  | inl s =>
    have m : mask (F.rectangle s) A = mask (F.rectangle s) B := mask_ext h
    simp [step, moves, m]
  | inr p =>
    rcases p with ⟨s,d⟩
    have m : mask (F.lines d) A = mask (F.lines d) B := mask_ext h
    simp [step, m]

theorem position_agree {A B : Table n} (b : ℕ)
    (h : agree (plan F.batch) A B b) : F.position A b = F.position B b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have old := ih (fun j hj => h j (by omega))
    rw [position, position, ← old]
    apply F.step_ext
    intro c hc
    exact h b (by omega) c (by simpa [plan, batch] using hc)

theorem causal (H : ℕ) : Causal (fun _ => True) (plan F.batch) (F.answer H) H := by
  constructor
  · intro A B _ _ b _ h
    simp [plan, batch, F.position_agree b h]
  · intro A B _ _ h
    simp [answer, F.position_agree H h]

theorem position_even (A : Table n) (t : ℕ) :
    F.position A (2*t) = .inl (F.stage A t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+1+1 by omega, position, position, ih]
    rfl

theorem position_odd (A : Table n) (t : ℕ) :
    F.position A (2*t+1) = .inr (F.stage A t, F.moves (F.stage A t) A) := by
  rw [position, F.position_even]
  rfl

/-- At horizon 2t+1 the last batch was exactly the rectangle of stage t,
and the output is already available when its answers arrive. -/
theorem last_rectangle (A : Table n) (t : ℕ) :
    F.batch A (2*t) = F.rectangle (F.stage A t) ∧
      F.answer (2*t+1) A = F.output (F.stage A t) (F.moves (F.stage A t) A) := by
  simp [batch, answer, F.position_even, F.position_odd, queries]

private theorem card_lines (d : D) (K : ℕ)
    (hr : (F.rowSupport d).card ≤ K) (hc : (F.colSupport d).card ≤ K) :
    (F.lines d).card ≤ 2*n*K := by
  calc
    _ ≤ (F.rowSupport d ×ˢ (univ : Finset (Fin n))).card +
          ((univ : Finset (Fin n)) ×ˢ F.colSupport d).card := card_union_le _ _
    _ = (F.rowSupport d).card*n + n*(F.colSupport d).card := by simp
    _ ≤ K*n + n*K := Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul_left _ hc)
    _ = _ := by ring

/-- Exact cached address count is bounded by the last rectangle plus only
the preceding t support scans. Both supports and all rectangles may depend
on earlier answers. It suffices to know their bounds along this input path. -/
theorem distinct_le (A : Table n) (t K : ℕ)
    (nested : ∀ a ≤ t, F.rectangle (F.stage A a) ⊆ F.rectangle (F.stage A t))
    (rowK : ∀ a < t, (F.rowSupport (F.moves (F.stage A a) A)).card ≤ K)
    (colK : ∀ a < t, (F.colSupport (F.moves (F.stage A a) A)).card ≤ K) :
    Protocol.distinct F.batch A (2*t+1) ≤
      (F.rows (F.stage A t)).card * (F.cols (F.stage A t)).card + 2*n*K*t := by
  let scans := fun a => F.lines (F.moves (F.stage A a) A)
  let lastRect := F.rectangle (F.stage A t)
  have sub : (range (2*t+1)).biUnion (F.batch A) ⊆ lastRect ∪ (range t).biUnion scans := by
    intro c hc
    obtain ⟨b,hb,hc⟩ := mem_biUnion.mp hc
    have hb' := mem_range.mp hb
    by_cases he : b = 2*(b/2)
    · have eq : F.batch A b = F.rectangle (F.stage A (b/2)) := by
        calc F.batch A b = F.batch A (2*(b/2)) := congrArg (F.batch A) he
             _ = _ := (F.last_rectangle A _).1
      exact mem_union_left _ (nested (b/2) (by omega) (eq ▸ hc))
    · have ho : b = 2*(b/2)+1 := by omega
      have eq : F.batch A b = scans (b/2) := by
        calc F.batch A b = F.batch A (2*(b/2)+1) := congrArg (F.batch A) ho
             _ = _ := by simp [batch, F.position_odd, queries, scans]
      exact mem_union_right _ (mem_biUnion.mpr ⟨b/2,mem_range.mpr (by omega), eq ▸ hc⟩)
  have scanBound : ((range t).biUnion scans).card ≤ t*(2*n*K) := by
    calc
      _ ≤ ∑ a ∈ range t, (scans a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ range t, 2*n*K := sum_le_sum fun a ha =>
        F.card_lines _ _ (rowK a (mem_range.mp ha)) (colK a (mem_range.mp ha))
      _ = _ := by simp
  calc
    _ ≤ (lastRect ∪ (range t).biUnion scans).card := card_le_card sub
    _ ≤ lastRect.card + ((range t).biUnion scans).card := card_union_le _ _
    _ ≤ lastRect.card + t*(2*n*K) := Nat.add_le_add_left scanBound _
    _ = _ := by simp [lastRect, rectangle, Nat.mul_comm]

/-- The pre-batch hard-cap rule and its transcript-only decoder coincide
with the local last-stage answer on every affordable path. -/
theorem actual_run (A : Table n) (t Q : ℕ) :
    let tr := run (rule 0 F.batch Q) (fun _ => A) (2*t+1)
    tr.length = 2*t+1 ∧ queryCount tr ≤ Q ∧
      (Protocol.distinct F.batch A (2*t+1) ≤ Q →
        read 0 (F.answer (2*t+1)) tr =
          F.output (F.stage A t) (F.moves (F.stage A t) A)) := by
  obtain ⟨hl,hc,ho⟩ := explicit_run (F.causal (2*t+1)) 0 Q A
  exact ⟨hl,hc,fun ha => (ho ha).trans (F.last_rectangle A t).2⟩

/-- The corrected run changes only the computation on the rectangle.
Both runs retain the same local line scan, state transition and decoder. -/
def withCompute (compute : S → Table n → D) : Algorithm n S D Y :=
  { F with compute := compute }

/-- A trigger is tested on the original trajectory, before its answers
can lead to a different later rectangle. -/
def triggered (test : S → Table n → Prop) (A : Table n) (t : ℕ) : Prop :=
  ∃ k ≤ t, test (F.stage A k) (mask (F.rectangle (F.stage A k)) A)

theorem quiet_stage (g : S → Table n → D) (test : S → Table n → Prop)
    (same : ∀ s M, ¬test s M → g s M = F.compute s M) (A : Table n) (t : ℕ)
    (quiet : ¬ F.triggered test A t) : ∀ k ≤ t,
      (F.withCompute g).stage A k = F.stage A k ∧
      (F.withCompute g).moves ((F.withCompute g).stage A k) A = F.moves (F.stage A k) A := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨rfl, same _ _ (fun h => quiet ⟨0, Nat.zero_le _, h⟩)⟩
  | succ k ih =>
    intro hk
    obtain ⟨state, move⟩ := ih (by omega)
    rw [state] at move
    have st : (F.withCompute g).stage A (k+1) = F.stage A (k+1) := by
      simp only [stage, move, state]
      rfl
    refine ⟨st, ?_⟩
    rw [st]
    exact same _ _ (fun h => quiet ⟨_,hk,h⟩)

theorem quiet_replay (g : S → Table n → D) (test : S → Table n → Prop)
    (same : ∀ s M, ¬test s M → g s M = F.compute s M) (A : Table n) (t : ℕ)
    (quiet : ¬ F.triggered test A t) :
    (∀ b < 2*t+1, (F.withCompute g).batch A b = F.batch A b) ∧
      (F.withCompute g).answer (2*t+1) A = F.answer (2*t+1) A := by
  have path := F.quiet_stage g test same A t quiet
  constructor
  · intro b hb
    have ⟨hs,hm⟩ := path (b/2) (by omega)
    by_cases even : b = 2*(b/2)
    · calc
        _ = (F.withCompute g).batch A (2*(b/2)) := congrArg _ even
        _ = F.batch A (2*(b/2)) := by simp only [batch, position_even, queries, hs]; rfl
        _ = _ := congrArg _ even.symm
    · have odd : b = 2*(b/2)+1 := by omega
      calc
        _ = (F.withCompute g).batch A (2*(b/2)+1) := congrArg _ odd
        _ = F.batch A (2*(b/2)+1) := by simp only [batch, position_odd, queries, hm]; rfl
        _ = _ := congrArg _ odd.symm
  · obtain ⟨hs,hm⟩ := path t le_rfl
    rw [hs] at hm
    simp only [answer, position_odd, hm, hs]
    rfl

/-- On every tape where the raw trigger is absent the exact cached bill
is charged to the raw nested rectangle and support scans. On every other
tape it is bounded even if all later observations and supports diverge. -/
theorem corrected_cost (g : S → Table n → D) (test : S → Table n → Prop)
    (same : ∀ s M, ¬test s M → g s M = F.compute s M) (A : Table n) (t K : ℕ)
    (nested : ∀ a ≤ t, F.rectangle (F.stage A a) ⊆ F.rectangle (F.stage A t))
    (rowK : ∀ a < t, (F.rowSupport (F.moves (F.stage A a) A)).card ≤ K)
    (colK : ∀ a < t, (F.colSupport (F.moves (F.stage A a) A)).card ≤ K)
    [Decidable (F.triggered test A t)] :
    Protocol.distinct (F.withCompute g).batch A (2*t+1) ≤
      (F.rows (F.stage A t)).card * (F.cols (F.stage A t)).card + 2*n*K*t +
        (if F.triggered test A t then n*n else 0) := by
  by_cases bad : F.triggered test A t
  · have allCells : Protocol.distinct (F.withCompute g).batch A (2*t+1) ≤ n*n := by
      simpa only [Protocol.distinct, Fintype.card_prod, Fintype.card_fin] using
        card_le_univ ((range (2*t+1)).biUnion ((F.withCompute g).batch A))
    simp only [if_pos bad]
    omega
  · have sameBill : Protocol.distinct (F.withCompute g).batch A (2*t+1) =
        Protocol.distinct F.batch A (2*t+1) := by
      unfold Protocol.distinct
      congr 1
      exact biUnion_congr rfl fun b hb => (F.quiet_replay g test same A t bad).1 b (mem_range.mp hb)
    rw [sameBill, if_neg bad, Nat.add_zero]
    exact F.distinct_le A t K nested rowK colK

#print axioms actual_run
#print axioms distinct_le
#print axioms corrected_cost
end Algorithm
end Paper01.SingleLog.RectangleRun
