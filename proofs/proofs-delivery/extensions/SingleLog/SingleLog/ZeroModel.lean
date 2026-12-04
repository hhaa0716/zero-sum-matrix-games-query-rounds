import SingleLog.ExactBranch
import SingleLog.PrivateTape
import SingleLog.RectangleRun

/-! Zero-error joint protocols in the adaptive entry-query model.
The bound on the expected number of paid entries uses the actual
input-dependent transcript on the same private tape as the report. -/
namespace Paper01.SingleLog.ZeroBranchPublic
open RectangleRun Paper01.Adaptive Parameters MeasureTheory
noncomputable section

/-- A single input-independent protocol works on every bounded rational
table. Every tape gives both guarantees. The budget is in expectation
on each fixed table, with a separate deterministic full-table cap. -/
def HasJointAlgorithm (n : ℕ) [NeZero n] (s : ℝ) (batches : ℕ) (q : ℝ) : Prop :=
  ∃ (Ω : Type) (fin : Fintype Ω) (_inh : Nonempty Ω) (b : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (decode : Ω → Transcript (Cell n) ℚ → ExactBranch.Report n),
    b ≤ batches ∧ ∀ A : Table n, (∀ c, 0≤A c ∧ A c≤1) →
      (∀ w, let tr := run (ask w) (fun _ => A) b
            tr.length = b ∧ queryCount tr ≤ n*n ∧ ExactBranch.jointGood A s (decode w tr)) ∧
      @PrivateTape.uniform Ω fin (fun w => (queryCount (run (ask w) (fun _ => A) b) : ℝ)) ≤ q

theorem relax {n : ℕ} [NeZero n] {s q q' : ℝ} {b b' : ℕ}
    (alg : HasJointAlgorithm n s b q) (hb : b ≤ b') (hq : q ≤ q') :
    HasJointAlgorithm n s b' q' := by
  obtain ⟨Ω,fin,inh,t,ask,decode,ht,good⟩ := alg
  refine ⟨Ω,fin,inh,t,ask,decode,ht.trans hb,fun A hA => ?_⟩
  obtain ⟨path,mean⟩ := good A hA
  exact ⟨path,mean.trans hq⟩

/-- The finite per-input expectation bound, including the small-dimension branch. -/
def expectedCap (n T : ℕ) (δ : ℝ) := min (n*n) (15*n*compression n T δ)

theorem expectedCap_le_cap (n T : ℕ) (δ : ℝ) : expectedCap n T δ ≤ cap n T δ := by
  unfold expectedCap cap
  split
  · exact min_le_left _ _
  · apply min_le_min_left
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n (by decide : 15 ≤ 45))

private theorem expectedCap_full {n T : ℕ} {δ : ℝ} (full : n≤T ∨ n≤compression n T δ) :
    expectedCap n T δ = n*n := by
  have step : T ≤ compression n T δ := by
    simpa [compression] using Nat.mul_le_mul_left T (Nat.succ_le_succ (Nat.zero_le (samples n T δ)))
  have nd := full.elim (fun h => h.trans step) id
  apply min_eq_left
  exact (Nat.mul_le_mul_left n nd).trans (Nat.mul_le_mul_right _ (by omega))

theorem full_branch (n T : ℕ) [NeZero n] (s : ℝ) (hs : 0≤s) (hT : 1<T)
    (full : n≤T ∨ n≤compression n T (excess s T)) :
    HasJointAlgorithm n s (2*T-1) (expectedCap n T (excess s T)) := by
  refine ⟨Unit,inferInstance,inferInstance,1,fun _ => ExactBranch.fullAsk n,
    fun _ => ExactBranch.fullDecode n,by omega,fun A _ => ?_⟩
  obtain ⟨len,cost,v,gap⟩ := ExactBranch.actual_full_batch n A
  have correct : ExactBranch.jointGood A s
      (ExactBranch.fullDecode n (run (ExactBranch.fullAsk n) (fun _ => A) 1)) := by
    refine ⟨?_,gap.trans hs⟩
    rw [v,sub_self,abs_zero]
    positivity
  refine ⟨fun _ => ⟨len,cost,correct⟩,?_⟩
  rw [PrivateTape.uniform_const, expectedCap_full full]
  exact_mod_cast cost

/-- Package a genuine finite-tape paid-query protocol. The pathwise full-table
cap bounds its actual expectation as well. -/
theorem of_protocol {n T : ℕ} [NeZero n] {s : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ask : Ω → Rule (Cell n) ℚ) (decode : Ω → Transcript (Cell n) ℚ → ExactBranch.Report n)
    (cert : ∀ A : Table n, (∀ c, 0≤A c ∧ A c≤1) →
      (∀ w, let tr := run (ask w) (fun _ => A) (2*T-1)
            tr.length = 2*T-1 ∧ queryCount tr ≤ n*n ∧ ExactBranch.jointGood A s (decode w tr)) ∧
      (∫ w, (queryCount (run (ask w) (fun _ => A) (2*T-1)) : ℝ)
        ∂(PMF.uniformOfFintype Ω).toMeasure) ≤ 15*n*(compression n T (excess s T) : ℝ)) :
    HasJointAlgorithm n s (2*T-1) (expectedCap n T (excess s T)) := by
  refine ⟨Ω,inferInstance,inferInstance,2*T-1,ask,decode,le_rfl,fun A hA => ?_⟩
  obtain ⟨path,mean⟩ := cert A hA
  refine ⟨path,?_⟩
  rw [← PrivateTape.uniform_integral]
  simp only [expectedCap, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
  refine le_min ?_ mean
  calc
    _ ≤ ∫ _ : Ω, (n:ℝ)*n ∂(PMF.uniformOfFintype Ω).toMeasure := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro w
      change (queryCount (run (ask w) (fun _ => A) (2*T-1)) : ℝ) ≤ (n:ℝ)*n
      exact_mod_cast (path w).2.1
    _ = _ := by simp

#print axioms full_branch
#print axioms of_protocol
end
end Paper01.SingleLog.ZeroBranchPublic
