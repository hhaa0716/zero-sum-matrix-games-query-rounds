import CurveHighUpperBill
import CurveHighUpperSchedule

/-! The dimension threshold works simultaneously over the entire high-budget
interval. This estimate applies to the actual rounded schedule of the
two-scale full-grid protocol. -/
namespace Paper01.CurveHighUpperCost
open Filter FrontUpperParameters FrontUpperSetup
noncomputable section

theorem estimate_of {n : ℕ} {f : ℝ} (hn : 4 ≤ n) (hx : 1 ≤ Real.log n)
    (K : CurveHighUpperBill.budgetConstant ≤ Real.log n)
    (low : 128*Real.log (Real.log n) ≤ f) (hf : 0 ≤ f) :
    let x := Real.log (n:ℝ)
    let a := f/(4*x)
    let s := 1/x
    0 < a → a ≤ 1 → (delta s)⁻¹ ≤ 64*x → -Real.log (xi a s) ≤ x →
    (steps a s:ℝ) ≤ 2000*x → (gridSize s:ℝ) ≤ 4*x →
    (paid n a s:ℝ) ≤ n*Real.exp f := by
  intro x a s ha ha1 ei conf time grid
  have xp : 0 < x := by dsimp [x]; linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have slope : (n:ℝ)^a = Real.exp (f/4) := by
    rw [Real.rpow_def_of_pos np]
    change Real.exp (x*(f/(4*x))) = Real.exp (f/4)
    congr 1
    field_simp
  have bound := CurveHighUpperBill.raw hn (x:=x) (a:=a) (s:=s) (f:=f)
    rfl hx ha ha1 (one_div_pos.mpr xp) ei conf slope hf time grid
  have absorb := CurveHighUpperBill.absorb hx K low
  calc
    _ ≤ CurveHighUpperBill.budgetConstant*n*Real.exp (f/4)*x^12 := bound
    _ = (n:ℝ)*(CurveHighUpperBill.budgetConstant*Real.exp (f/4)*x^12) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left absorb np.le

theorem estimate :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℝ, 128*Real.log (Real.log n) ≤ f → f ≤ Real.log n →
      let x := Real.log (n:ℝ)
      let a := f/(4*x)
      let s := 1/x
      (FrontGridRate.rounds a s:ℝ) ≤ 1548*(x/Real.sqrt f) ∧
      (paid n a s:ℝ) ≤ n*Real.exp f := by
  have xl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [CurveHighUpperSchedule.bounds,eventually_ge_atTop (4:ℕ),
    xl.eventually_ge_atTop CurveHighUpperBill.budgetConstant,
    xl.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp xl).eventually_ge_atTop 0]
    with n schedule hn K hx hy
  intro f low high
  change 0 ≤ Real.log (Real.log (n:ℝ)) at hy
  obtain ⟨ha,ha1,_,tol,conf,time,grid,hR⟩ := schedule f low high
  exact ⟨hR,estimate_of hn hx K low (by linarith) ha (ha1.trans (by norm_num)) tol conf time grid⟩

#print axioms estimate

end
end Paper01.CurveHighUpperCost
