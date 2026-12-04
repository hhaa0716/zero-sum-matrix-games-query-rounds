import ZeroPublicMeas
import ZeroPublicSampler
import ZeroPublicProduct
import EarlyPublicProbability
import GroupedQueryUpper

/-! The early-stopping grouped solver and the fresh verification sample
live on the same product tape for every input. Its fallback probability is
bounded on the actual product measure. -/
namespace Paper01.Upper.ZeroPublicRisk
open MeasureTheory Finset DenseStage DenseOuter GroupedParameters StageBudget LasVegasActual ZeroError
open scoped Classical
noncomputable section

abbrev Seeds (s : ℝ) (hs : 0<s) := GroupedQueryUpper.Seeds (s/2) (half_pos hs) × unitInterval
def law (s : ℝ) (hs : 0<s) : Measure (Seeds s hs) :=
  (GroupedPrivateMain.tapeLaw (s/2) (half_pos hs)).prod volume
instance (s : ℝ) (hs : 0<s) : IsProbabilityMeasure (law s hs) := by unfold law; infer_instance

variable {n : ℕ} [NeZero n]

def candidate (A : Matrix n) (a s : ℝ) (hs : 0<s) :=
  EarlyPublicProbability.outcome A a (s/2) (adjusted n a s) (half_pos hs)

theorem samplePositive (s : ℝ) (hs : 0<s) : 0 < verifierCount n s :=
  (verifier_sample_budget (NeZero.pos n) hs).1

def backup (A : Matrix n) (a s : ℝ) (hs : 0<s) : Set (Seeds s hs) :=
  {p | ZeroPublicSampler.bad A s (samplePositive (n:=n) s hs) (candidate A a s hs p.1) p.2}

theorem candidate_meas (A : Matrix n) (a s : ℝ) (hs : 0<s) (B : DenseOuter.State n → Prop) :
    MeasurableSet {w | B (candidate A a s hs w)} :=
  (EarlyPublicProbability.event_law A a _ _ _ B).1

theorem candidate_finite (A : Matrix n) (a s : ℝ) (hs : 0<s) :
    (Set.range (candidate A a s hs)).Finite := EarlyPublicProbability.finite_range A a _ _ _

theorem measurable_backup (A : Matrix n) (a s : ℝ) (hs : 0<s) : MeasurableSet (backup A a s hs) :=
  ZeroPublicMeas.joint_event (candidate A a s hs) (candidate_finite A a s hs)
    (fun b => candidate_meas A a s hs (·=b)) _ (fun b =>
      (ZeroPublicSampler.reject_law A s (samplePositive (n:=n) s hs) b).1)

theorem candidate_risk (hn : 1<n) (A : Matrix n) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1) :
    (GroupedPrivateMain.tapeLaw (s/2) (half_pos hs)).real {w | unsuccessful A (s/2) (candidate A a s hs w)}
      ≤ zeta n := by
  have he1 : s/2<1 := by linarith
  have hξ := adjusted_range (by omega : 0<n) a hs hs1
  have hb := EarlyPublicProbability.failure_bound hn A unit a (s/2) (adjusted n a s) ha (half_pos hs) hξ.1 hξ.2
  have hz := (zeta_range (NeZero.pos n)).1
  apply hb.trans
  calc
    _ = (∑ j ∈ range (stages (s/2) (half_pos hs)), (steps a (tolerance j):ℝ)*((H a:ℝ)+3)*allowance a (s/2)) * zeta n := by
      simp only [adjusted,sum_mul,mul_assoc]
    _ ≤ (1/6:ℝ)*zeta n := mul_le_mul_of_nonneg_right (failure_sum ha (half_pos hs) he1) hz.le
    _ ≤ _ := by linarith

theorem conditional_bound (A : Matrix n) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (s : ℝ) (hs : 0<s) (b : DenseOuter.State n) (good : ¬unsuccessful A (s/2) b) :
    (volume : Measure unitInterval).real {u | ZeroPublicSampler.bad A s
      (samplePositive (n:=n) s hs) b u} ≤ 2*zeta n := by
  rw [(ZeroPublicSampler.reject_law A s (samplePositive (n:=n) s hs) b).2]
  cases b with
  | none => exact False.elim (good trivial)
  | some b =>
    have hgap : IntervalSolver.fullGap A b.row b.col ≤ s/2 := (Classical.not_not.mp good).1
    obtain ⟨hk,hbudget⟩ := verifier_sample_budget (NeZero.pos n) hs
    exact backup_conditional hk A unit b.row b.col s (zeta n) hs.le (zeta_range (NeZero.pos n)).1 hgap
      (by simpa only [Fintype.card_fin,zeta] using hbudget) (by simpa only [Fintype.card_fin,zeta] using hbudget)

theorem fallback_mass (hn : 1<n) (A : Matrix n) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1) :
    (law s hs).real (backup A a s hs) ≤ 3*zeta n := by
  exact ZeroPublicProduct.bound (GroupedPrivateMain.tapeLaw (s/2) (half_pos hs)) volume
    (backup A a s hs) {w | unsuccessful A (s/2) (candidate A a s hs w)} (zeta n) (zeta_range (NeZero.pos n)).1.le (measurable_backup A a s hs)
    (candidate_meas A a s hs _) (candidate_risk hn A unit a s ha hs hs1)
    (fun w hw => conditional_bound A unit s hs _ hw)

#print axioms fallback_mass
end
end Paper01.Upper.ZeroPublicRisk
