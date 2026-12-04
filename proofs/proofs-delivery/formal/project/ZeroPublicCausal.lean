import LasVegasEntries
import GroupedQueryUpper

/-! The two terminal verification slots of the zero-error algorithm, as
history-only entry-query rules. The terminal samples may depend on the
inner answer and on a fixed private seed. The check and its possible
full-table fallback are charged on the same path as the returned answer. -/
namespace Paper01.Upper.ZeroPublicCausal

open Finset Paper01.Adaptive CausalCompiler GroupedQueryUpper
open ZeroError IntervalSolver LasVegasActual LasVegasEntries
open scoped Classical
noncomputable section

variable {n k : ℕ} [NeZero n]

abbrev Draw (n k : ℕ) :=
  DenseOuter.State n → (Fin k → Fin n) × (Fin k → Fin n)

def checkPlan (s : ℝ) (hk : 0 < k) (b : DenseOuter.State n) (r c : Fin k → Fin n) :
    Plans (Fin n × Fin n) ℚ := fun A t =>
  match t, b with
  | 0, none => univ.toList
  | 0, some _ => (checkBatch r c).toList
  | 1, some _ => if fullGap (realBoard A) (empiricalMix hk r) (empiricalMix hk c) ≤ s
      then [] else univ.toList
  | _, _ => []

private theorem local_ends {A B : MatrixBoard n} (hk : 0 < k) (r c : Fin k → Fin n)
    (h : ∀ p ∈ checkBatch r c, A p = B p) :
    lo (realBoard A) (empiricalMix hk r) = lo (realBoard B) (empiricalMix hk r) ∧
    hi (realBoard A) (empiricalMix hk c) = hi (realBoard B) (empiricalMix hk c) :=
  verification_query_local hk r c (realBoard A) (realBoard B)
    (fun p hp => congrArg (fun v : ℚ => (v : ℝ)) (h p hp))

private theorem local_gap {A B : MatrixBoard n} (hk : 0 < k) (r c : Fin k → Fin n)
    (h : ∀ p ∈ checkBatch r c, A p = B p) :
    fullGap (realBoard A) (empiricalMix hk r) (empiricalMix hk c) =
    fullGap (realBoard B) (empiricalMix hk r) (empiricalMix hk c) := by
  obtain ⟨hl,hh⟩ := local_ends hk r c h
  exact congrArg₂ (· - ·) hh hl

theorem check_causal (ok : MatrixBoard n → Prop) (s : ℝ) (hk : 0 < k)
    (b : DenseOuter.State n) (r c : Fin k → Fin n) :
    Causal ok (checkPlan s hk b r c)
      (fun A => output (realBoard A) s k hk b r c) 2 := by
  constructor
  · intro A B _ _ t ht h
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · cases b <;> rfl
    · cases b with
      | none => rfl
      | some b =>
        have seen (p) (hp : p ∈ checkBatch r c) : A p = B p :=
          h 0 (by decide) p (by simpa [checkPlan] using hp)
        simp only [checkPlan, local_gap hk r c seen]
  · intro A B _ _ h
    cases b with
    | none =>
      have eq : A = B := funext (fun p => h 0 (by decide) p (by simp [checkPlan]))
      rw [eq]
    | some b =>
      have seen (p) (hp : p ∈ checkBatch r c) : A p = B p :=
        h 0 (by decide) p (by simpa [checkPlan] using hp)
      by_cases good : fullGap (realBoard A) (empiricalMix hk r) (empiricalMix hk c) ≤ s
      · have same := local_gap hk r c seen
        have good' := same ▸ good
        obtain ⟨hl,hh⟩ := local_ends hk r c seen
        simp [output, verify, good, good', certificate, hl, hh]
      · have eq : A = B :=
          funext (fun p => h 1 (by decide) p (by simp [checkPlan, good]))
        rw [eq]

theorem check_cost (A : MatrixBoard n) (s : ℝ) (hk : 0 < k)
    (b : DenseOuter.State n) (r c : Fin k → Fin n) :
    (∑ j ∈ range 2, (checkPlan s hk b r c A j).length) =
      ((checkTrace (realBoard A) s b hk r c).map card).sum := by
  cases b with
  | none => simp [checkPlan,checkTrace,sum_range_succ]
  | some b =>
    by_cases good : fullGap (realBoard A) (empiricalMix hk r) (empiricalMix hk c) ≤ s <;>
      simp [checkPlan,checkTrace,sum_range_succ,good]

def plan (P : Plans (Fin n × Fin n) ℚ) (T : ℕ) (f : MatrixBoard n → DenseOuter.State n)
    (s : ℝ) (hk : 0 < k) (draw : Draw n k) : Plans (Fin n × Fin n) ℚ :=
  appendPlan P T f (fun b => checkPlan s hk b (draw b).1 (draw b).2)

def answer (f : MatrixBoard n → DenseOuter.State n) (s : ℝ) (hk : 0 < k) (draw : Draw n k)
    (A : MatrixBoard n) : State (Fin n) (Fin n) :=
  output (realBoard A) s k hk (f A) (draw (f A)).1 (draw (f A)).2

theorem plan_causal {ok : MatrixBoard n → Prop} {P : Plans (Fin n × Fin n) ℚ}
    {T : ℕ} {f : MatrixBoard n → DenseOuter.State n} (hp : Causal ok P f T)
    (s : ℝ) (hk : 0 < k) (draw : Draw n k) :
    Causal ok (plan P T f s hk draw) (answer f s hk draw) (T+2) :=
  append_causal hp (fun b => check_causal ok s hk b (draw b).1 (draw b).2)

theorem plan_cost (P : Plans (Fin n × Fin n) ℚ) (T : ℕ) (f : MatrixBoard n → DenseOuter.State n)
    (s : ℝ) (hk : 0 < k) (draw : Draw n k) (A : MatrixBoard n) :
    (∑ j ∈ range (T+2), (plan P T f s hk draw A j).length) =
      (∑ j ∈ range T, (P A j).length) +
      ((checkTrace (realBoard A) s (f A) hk (draw (f A)).1 (draw (f A)).2).map card).sum := by
  rw [plan, append_cost, check_cost]

theorem answer_correct (f : MatrixBoard n → DenseOuter.State n) (s : ℝ)
    (hs : 0 ≤ s) (hk : 0 < k) (draw : Draw n k) (A : MatrixBoard n) :
    let b := answer f s hk draw A
    fullGap (realBoard A) b.row b.col ≤ s ∧ |midpoint b - gameValue (realBoard A)| ≤ s/2 :=
  always_correct (realBoard A) s hs hk (f A) (draw (f A)).1 (draw (f A)).2

theorem compiled {ok : MatrixBoard n → Prop} {P : Plans (Fin n × Fin n) ℚ}
    {T : ℕ} {f : MatrixBoard n → DenseOuter.State n} (hp : Causal ok P f T)
    (s : ℝ) (hs : 0 ≤ s) (hk : 0 < k) (draw : Draw n k) (fallback : State (Fin n) (Fin n)) :
    ∃ (ask : Rule (Fin n × Fin n) ℚ)
      (out : Transcript (Fin n × Fin n) ℚ → State (Fin n) (Fin n)),
      ∀ A, ok A →
        let tr := run ask (fun _ => A) (T+2)
        let b := out tr
        b = answer f s hk draw A ∧
        (fullGap (realBoard A) b.row b.col ≤ s ∧ |midpoint b - gameValue (realBoard A)| ≤ s/2) ∧
        queryCount tr = (∑ j ∈ range T, (P A j).length) +
          ((checkTrace (realBoard A) s (f A) hk (draw (f A)).1 (draw (f A)).2).map card).sum := by
  let joined := plan P T f s hk draw
  have causal := plan_causal hp s hk draw
  refine ⟨queryRule ok joined, readOutput fallback ok joined (answer f s hk draw) (T+2), ?_⟩
  intro A hA
  dsimp only
  rw [compiled_output causal A hA fallback, compiled_cost causal A hA,
    plan_cost]
  exact ⟨rfl,answer_correct f s hs hk draw A,rfl⟩

#print axioms check_causal
#print axioms plan_causal
#print axioms compiled

end
end Paper01.Upper.ZeroPublicCausal
