import ZeroPublicSolver
import ZeroPublicSingleton

/-! The zero-error public rule in every positive dimension. In dimension one
the single observed payoff determines both the value and the saddle point.
All dimensions use the same input-independent probability space. -/
namespace Paper01.Upper.ZeroPublicFinal
open Paper01.Adaptive MeasureTheory ZeroPublicRisk
noncomputable section

theorem public_solver {n : ℕ} [NeZero n] (a s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s < 1) :
    ∃ T : ℕ, (T:ℝ) ≤ ZeroPublicScale.batchFactor a / Real.sqrt s ∧
      ∃ (ask : Seeds s hs → Rule (Fin n × Fin n) ℚ)
        (out : Seeds s hs → Transcript (Fin n × Fin n) ℚ → IntervalSolver.State (Fin n) (Fin n)),
        ZeroPublicSolver.Guarantee n a s hs T ask out := by
  by_cases one : n = 1
  · subst n
    refine ⟨1, ?_, ZeroPublicSingleton.ask, ZeroPublicSingleton.decode, ?_⟩
    · simpa using ZeroPublicScale.singleton_batches ha hs hs1
    · intro A _unit
      obtain ⟨win, count, meas, _integrable, expected⟩ :=
        ZeroPublicSingleton.protocol (law s hs) A s hs.le
      refine ⟨win, meas, ?_, ?_⟩
      · intro w
        exact (count w).le.trans (by decide)
      · rw [expected]
        exact le_min (by norm_num) (ZeroPublicScale.singleton_entries ha hs hs1)
  · exact ZeroPublicSolver.solver (by have h := NeZero.pos n; omega) a s ha ha1 hs hs1

theorem integrable_count {n : ℕ} [NeZero n] {a s : ℝ} {hs : 0 < s} {T : ℕ}
    {ask : Seeds s hs → Rule (Fin n × Fin n) ℚ}
    {out : Seeds s hs → Transcript (Fin n × Fin n) ℚ → IntervalSolver.State (Fin n) (Fin n)}
    (guarantee : ZeroPublicSolver.Guarantee n a s hs T ask out)
    (A : GroupedQueryUpper.MatrixBoard n)
    (hA : ∀ i j, GroupedQueryUpper.realBoard A i j ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun w => (queryCount (run (ask w) (fun _ => A) T):ℝ)) (law s hs) := by
  obtain ⟨_, hm, cap, _⟩ := guarantee A hA
  apply Integrable.of_bound ((measurable_of_countable (fun z : ℕ => (z:ℝ))).comp hm).aestronglyMeasurable
    ((n:ℝ)^2)
  apply Filter.Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  change (queryCount (run (ask w) (fun _ => A) T) : ℝ) ≤ (n:ℝ)^2
  exact_mod_cast (show queryCount (run (ask w) (fun _ => A) T) ≤ n^2 from cap w)

#print axioms public_solver
#print axioms integrable_count
end
end Paper01.Upper.ZeroPublicFinal
