import GapTierNumbers
import CurveBudgetOptimalLift
import CurveRationalFinitePilot
import CurveTierCompose
import CurveTierRateBridge

/-! At inverse-logarithmic precision, one multiscale protocol works on all
bounded rational inputs. The public resource caps also cover binary inputs
and either projection of the joint report. -/
namespace Paper01.CurveTierUniform
open Filter MeasureTheory BinaryReduction.WholeWindow
open GapTierCost GapTierPilotScale
noncomputable section

theorem upper (eps : ℝ) (he : 0 < eps) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ,
      (∀ [NeZero n] (D : InputClass) (t : Task),
        CurveBudgetOptimal.Pathwise.{0} n D t (1/Real.log n) R Q) ∧
      (R : ℝ) ≤ L * (Real.log n / Real.sqrt (Real.log (Real.log n))) ∧
      (Q : ℝ) ≤ C * n * (Real.log n)^(3+eps) := by
  obtain ⟨K,hK,numbers⟩ := GapTierParams.eventually_numbers eps he
  obtain ⟨C,L,hC,hL,rates⟩ := CurveTierRateBridge.rates eps K he hK
  refine ⟨C,L,hC,hL,?_⟩
  filter_upwards [numbers,rates,eventually_facts K hK,CurveTierRateBridge.eventually_scale,
    CurveRationalFinitePilot.uniform,eventually_ge_atTop (1:ℕ)] with n f bill w sc pilot hn
  let : NeZero n := ⟨by omega⟩
  let S := GapTierPhysical.scheme f
  obtain ⟨r,q,run,hr,hq⟩ := pilot (GapTierPilotScale.width n/2) sc.2.1
    (by linarith only [w.le_one])
  obtain ⟨P⟩ := run
  obtain ⟨pr,pq⟩ := CurveTierRateBridge.pilot_caps w hr (hq.trans (min_le_right _ _))
  obtain ⟨cr,cq⟩ := CurveTierRateBridge.combined_caps S w pr pq
  obtain ⟨query,clock⟩ := bill _ _ cr cq
  refine ⟨r + 2*S.horizon,q + GapTierTrial.FineCost S,?_,clock,query⟩
  intro _ D t
  exact ⟨P.Ω × GapTierWindow.Tape S.horizon,inferInstance,
    P.μ.prod (GapTierWindow.law S.horizon),inferInstance,
    CurveTierCompose.finite P.μ P.ask P.out w sc.2.2.2 S (CurveFineReliable.actual f)
      P.cap P.success D t⟩

/-- The batch coefficient is fixed before the coefficient of the query
budget is specified. The dimension threshold can depend on both. -/
theorem fixed_budget (p : ℝ) (hp : 3 < p) :
    ∃ L : ℝ, 0 < L ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ,
      (∀ [NeZero n] (D : InputClass) (t : Task),
        CurveBudgetOptimal.Pathwise.{0} n D t (1/Real.log n) R Q) ∧
      (R : ℝ) ≤ L * (Real.log n / Real.sqrt (Real.log (Real.log n))) ∧
      (Q : ℝ) ≤ c * n * (Real.log n)^p := by
  let eps := (p-3)/2
  have he : 0 < eps := by dsimp only [eps]; linarith
  have gap : 3+eps < p := by dsimp only [eps]; linarith
  obtain ⟨C,L,_,hL,alg⟩ := upper eps he
  refine ⟨L,hL,?_⟩
  intro c hc
  filter_upwards [alg,CurveTierRateBridge.absorb _ _ C c gap hc] with n run cap
  obtain ⟨R,Q,h,hr,hq⟩ := run
  exact ⟨R,Q,h,hr,hq.trans cap⟩

#print axioms upper
#print axioms fixed_budget
end
end Paper01.CurveTierUniform
