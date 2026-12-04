import GroupedQueryUpper
import GroupedUniformRates

/-! Section 5 in the actual entry-query model at all positive dimensions.
For fixed a the two constants are selected before n and s. The successful
event contains an actual returned pair and its simultaneous value estimate. -/
namespace Paper01.Upper.GroupedFinalRates

open MeasureTheory Paper01.Adaptive IntervalSolver
open scoped Classical
noncomputable section

def wins {n : ℕ} [NeZero n] (A : GroupedQueryUpper.MatrixBoard n) (s : ℝ)
    (r : DenseOuter.State n) : Prop :=
  ∃ b : DenseOuter.Bracket n, r = some b ∧
    fullGap (GroupedQueryUpper.realBoard A) b.row b.col ≤ s ∧
      |midpoint b - gameValue (GroupedQueryUpper.realBoard A)| ≤ s/2

theorem wins_iff {n : ℕ} [NeZero n] (A : GroupedQueryUpper.MatrixBoard n) (s : ℝ)
    (r : DenseOuter.State n) : wins A s r ↔ GroupedQueryUpper.correct A s r := by
  classical
  cases r <;> simp [wins, GroupedQueryUpper.correct, DenseOuter.unsuccessful]

/-- Paper 01, fixed-arbitrary entry-exponent form of Theorem 1.
A single algorithm is chosen before the original input matrix. For any
tape the total queries respect both the board size and the explicit
n^(1+a) precision-dependent cap. At least 5/6 of the private tapes return
a strategy pair and estimate satisfying both accuracy requirements. -/
theorem grouped_query_upper (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s), s < 1 →
      let _ : NeZero n := ⟨hn.ne'⟩
      ∃ (T : ℕ) (ask : GroupedQueryUpper.Seeds s hs → Rule (Fin n × Fin n) ℚ)
        (out : GroupedQueryUpper.Seeds s hs → Transcript (Fin n × Fin n) ℚ → DenseOuter.State n),
        (T:ℝ) ≤ C / Real.sqrt s ∧
        ∀ A : GroupedQueryUpper.MatrixBoard n,
          (∀ i j, GroupedQueryUpper.realBoard A i j ∈ Set.Icc (0:ℝ) 1) →
          let tr := fun w => run (ask w) (fun _ => A) T
          (∀ w, (queryCount (tr w):ℝ) ≤ min ((n:ℝ)^2)
            (K * ((n:ℝ)^(1+a) * s^(-(7/2:ℝ)) * Real.log (2*(n:ℝ)/s)^2))) ∧
          MeasurableSet {w | wins A s (out w (tr w))} ∧
            5/6 ≤ (GroupedQueryUpper.coinLaw s hs).real {w | wins A s (out w (tr w))} := by
  refine ⟨GroupedUniformRates.batchFactor a, GroupedUniformRates.queryFactor a,
    GroupedUniformRates.batch_factor_pos ha,
    lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro n hn s hs hs1
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ask,out,h⟩ := GroupedQueryUpper.public_solver (n:=n) a s ha hs hs1
  refine ⟨GroupedQueryUpper.length n a s hs,ask,out,GroupedUniformRates.batch_budget n a s ha hs hs1,?_⟩
  intro A hA
  dsimp only
  obtain ⟨cost,meas,prob⟩ := h A hA
  refine ⟨fun w => ?_, ?_, ?_⟩
  · have hm := GroupedUniformRates.entry_budget hn a s ha ha1 hs hs1
    exact (show
      ((queryCount (run (ask w) (fun _ => A) (GroupedQueryUpper.length n a s hs)):ℕ):ℝ)
        ≤ ((min (n^2) (GroupedQueryUpper.budget n a s hs):ℕ):ℝ) by exact_mod_cast cost w).trans hm
  · simpa only [wins_iff] using meas
  · simpa only [wins_iff] using prob

#print axioms grouped_query_upper
end
end Paper01.Upper.GroupedFinalRates
