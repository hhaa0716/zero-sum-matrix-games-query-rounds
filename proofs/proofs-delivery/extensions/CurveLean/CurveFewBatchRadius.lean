import CurveFewBatchLower
import CurveFewBatchUpper
import CurveProject
import DeterministicGuarantees

/-! The optimal absolute error is the infimum of the errors attainable on all
binary inputs with the specified cap on batches and worst-input expected
cost.  The dimension threshold in the bounds is uniform in the batch cap. -/
namespace Paper01.CurveFewBatch
open Filter MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
noncomputable section
universe u

/-- Null batches preserve the complete cost function and the success event
on the original private tape, including on unsuccessful paths. -/
theorem pad_batches {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n R b : ℕ} [NeZero n] {D : InputClass} {t : Task} {s q : ℝ}
    (le : R ≤ b) (alg : HasAlgorithm (n:=n) μ D t s R q) :
    HasAlgorithm (n:=n) μ D t s b q := by
  obtain ⟨ask,out,ready⟩ := alg
  let ask' (z : Ω) := Upper.DeterministicGuarantees.pad R (ask z)
  let out' (z : Ω) (tr : Transcript (Cell n) ℚ) := out z (tr.drop (b-R))
  refine ⟨ask',out',?_⟩
  intro A hA
  have record (z : Ω) := Upper.DeterministicGuarantees.padded_record
    (ask z) (fun _ ij => A ij.1 ij.2) le
  have bill (z : Ω) : queryCount (observe ask' b A z) =
      queryCount (observe ask R A z) := (record z).2
  have report (z : Ω) : out' z (observe ask' b A z) = out z (observe ask R A z) :=
    congrArg (out z) (record z).1
  obtain ⟨mc,ic,ec,mw,win⟩ := ready A hA
  constructor
  · simpa only [bill] using mc
  · simpa only [bill] using ic
  · simpa only [bill] using ec
  · simpa only [report] using mw
  · simpa only [report] using win

/-- The absolute error is ε; the original estimation task takes a width of
2ε. Both the tape law and the single rule may depend on n and b. -/
def attainable (n b : ℕ) [NeZero n] (budget : ℝ) : Set ℝ :=
  {ε | ∃ (Ω : Type u) (m : MeasurableSpace Ω), letI := m
      ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∃ (R : ℕ) (q : ℝ), R ≤ b ∧ q ≤ budget ∧
          HasAlgorithm (n:=n) μ .binary .value (2*ε) R q}

def optimalRadius (n b : ℕ) [NeZero n] (budget : ℝ) : ℝ :=
  sInf (attainable.{u} n b budget)

/-- The upper witness also works in the universe of any competing private
tape. Transport its law, rule and decoder through a measurable equivalence. -/
private theorem lift_tape {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {n R : ℕ} [NeZero n] {D : InputClass} {t : Task} {s q : ℝ}
    (alg : HasAlgorithm (n:=n) μ D t s R q) :
    HasAlgorithm (n:=n) (μ.map (ULift.up : Ω → ULift.{u} Ω)) D t s R q := by
  obtain ⟨ask,out,ready⟩ := alg
  let e : Ω ≃ᵐ ULift.{u} Ω := MeasurableEquiv.ulift.symm
  let ask' (w : ULift.{u} Ω) := ask w.down
  let out' (w : ULift.{u} Ω) := out w.down
  refine ⟨ask',out',?_⟩
  intro A hA
  have ok := ready A hA
  let cost (w : ULift.{u} Ω) : ℝ := queryCount (observe ask' R A w)
  refine ⟨ok.mcost.comp measurable_down, (integrable_map_equiv e cost).2 ok.icost,
    (integral_map_equiv e cost).le.trans ok.cost, ok.mwin.preimage measurable_down, ?_⟩
  let wins := {w | Good A s t (out w (observe ask R A w))}
  change (2/3 : ℝ) ≤ (μ.map (ULift.up : Ω → ULift.{u} Ω)).real (ULift.down ⁻¹' wins)
  calc
    (2/3 : ℝ) ≤ μ.real (ULift.up ⁻¹' (ULift.down ⁻¹' wins : Set (ULift.{u} Ω))) := ok.win
    _ = _ := (map_measureReal_apply measurable_up (ok.mwin.preimage measurable_down)).symm

/-- For every fixed positive constant in the strict budget, these bounds
hold for all sufficiently large dimensions, simultaneously at every cap
in the stated range. The upper endpoint is itself attained. -/
theorem radius_bounds (C : ℝ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ), 1 ≤ b →
      (b:ℝ) ≤ Real.log n / (128 * Real.log (Real.log n)) →
      let budget := C*n*(Real.log n)^3
      1025/(b:ℝ) ∈ attainable.{u} n b budget ∧
      1/(4*((b:ℝ)+1)) ≤ optimalRadius.{u} n b budget ∧
      optimalRadius.{u} n b budget ≤ 1025/(b:ℝ) := by
  filter_upwards [joint_upper C hC,radius_lower.{u} C] with n up low
  intro _ b hb cap
  let budget := C*(n:ℝ)*(Real.log n)^3
  have lower : ∀ ε ∈ attainable.{u} n b budget, 1/(4*((b:ℝ)+1)) ≤ ε := by
    rintro ε ⟨Ω,m,μ,prob,R,q,hr,hq,alg⟩
    let := m
    let := prob
    exact low b hb cap ε μ q hq (pad_batches hr alg)
  obtain ⟨R,Q,alg,hr,hq⟩ := up b hb cap
  obtain ⟨Ω,m,μ,prob,val⟩ := CurveJoint.project alg .value
  let := m
  let := prob
  have cert : 1025/(b:ℝ) ∈ attainable.{u} n b budget := by
    refine ⟨ULift.{u} Ω,inferInstance,μ.map ULift.up,inferInstance,R,(Q:ℝ),hr,hq,?_⟩
    rw [show 2*(1025/(b:ℝ)) = 2050/(b:ℝ) by ring]
    exact lift_tape μ val.hasAlgorithm
  exact ⟨cert, le_csInf ⟨_,cert⟩ lower, csInf_le ⟨_,lower⟩ cert⟩

theorem radius_order (C : ℝ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ), 1 ≤ b →
      (b:ℝ) ≤ Real.log n / (128 * Real.log (Real.log n)) →
      let budget := C*n*(Real.log n)^3
      1/(8*(b:ℝ)) ≤ optimalRadius.{u} n b budget ∧
      optimalRadius.{u} n b budget ≤ 1025/(b:ℝ) := by
  filter_upwards [radius_bounds.{u} C hC] with n bounds
  intro _ b hb cap
  obtain ⟨_,lo,hi⟩ := bounds b hb cap
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  exact ⟨(one_div_le_one_div_of_le (by positivity) (by linarith)).trans lo,hi⟩

#print axioms pad_batches
#print axioms radius_bounds
#print axioms radius_order
end
end Paper01.CurveFewBatch
