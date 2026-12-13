import M5Budget
import FrontBitRates

namespace Review.Manuscript
open Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow MeasureTheory
noncomputable section

/-- The extra query exponent is chosen from K alone, before s. Only the
multiplicative constant and the dimension threshold may then depend on s.
One bound works simultaneously for all tasks and both input classes. -/
theorem deadline_uniform (K : ℝ) (hK : 1 ≤ K) :
    let L := ⌊36*K^2⌋₊
    let δ := 1/(L:ℝ)
    1/(144*K^2) < δ ∧ ∀ s : ℝ, 0 < s → s < 1/(144*K^2) →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n]
      (D : InputClass) (t : BinaryReduction.WholeWindow.Task) (R : ℕ) (Q : ℝ),
      (R:ℝ) ≤ K/Real.sqrt s → capped n D t s Q R → c*(n:ℝ)^(1+δ) ≤ Q := by
  intro L δ
  have kp : 0 < K := by linarith
  have k1 : 1 ≤ K^2 := by nlinarith [sq_nonneg (K-1)]
  have ls : (L:ℝ) ≤ 36*K^2 := Nat.floor_le (by positivity)
  have ll : 16*K^2 ≤ (L:ℝ) := by
    linarith only [k1,show 36*K^2 < (L:ℝ)+1 from Nat.lt_floor_add_one _]
  have lp : 0 < (L:ℝ) := by linarith
  have l2 : 2 ≤ (L:ℝ) := by linarith
  refine ⟨one_div_lt_one_div_of_lt lp (by linarith),?_⟩
  intro s sp fine
  have sl : s * L ≤ 1/4 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 144*K^2)).mp fine
    linarith only [mul_le_mul_of_nonneg_left ls sp.le, h]
  let y := Real.sqrt (1/(4*s*(L:ℝ)))
  have yp : 0 ≤ y := Real.sqrt_nonneg _
  have ys : y^2 = 1/(4*s*(L:ℝ)) := Real.sq_sqrt (by positivity)
  have one : 1 ≤ y := by
    have h : 1 ≤ 1/(4*s*(L:ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    nlinarith only [h,ys,yp]
  let h := ⌊y⌋₊
  have hp : 1 ≤ h := (Nat.le_floor_iff yp).mpr (by simpa using one)
  have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (h:ℝ) := by linarith
  have hy : (h:ℝ) ≤ y := Nat.floor_le yp
  have yh : y ≤ 2*(h:ℝ) := by linarith only [Nat.lt_floor_add_one y,h1]
  have yid : y^2*(4*s*(L:ℝ)) = 1 := (eq_div_iff (by positivity)).mp ys
  have hcomp := mul_le_mul_of_nonneg_right
    (sq_le_sq' (by linarith : -y ≤ (h:ℝ)) hy) (by positivity : 0 ≤ 4*s*(L:ℝ))
  have ycomp := mul_le_mul_of_nonneg_right
    (sq_le_sq' (by linarith : -(2*(h:ℝ)) ≤ y) yh) (by positivity : 0 ≤ 4*s*(L:ℝ))
  have large : 1/16 ≤ (h:ℝ)^2*s*L := by nlinarith only [yid,ycomp]
  have small : (h:ℝ)^2*s*L ≤ 1/4 := by nlinarith only [yid,hcomp]
  have gap : s < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have g : 2 ≤ (h:ℝ)*L := by nlinarith only [h1,l2]
    nlinarith only [small, mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ s*h)]
  have clock : K/Real.sqrt s ≤ (h:ℝ)*L := by
    apply (div_le_iff₀ (by positivity)).mpr
    have w : K^2 ≤ ((h:ℝ)*L * Real.sqrt s)^2 := by
      rw [mul_pow, Real.sq_sqrt sp.le]
      nlinarith only [ll,mul_le_mul_of_nonneg_right large lp.le]
    nlinarith only [w, kp, show 0 ≤ (h:ℝ)*L*Real.sqrt s by positivity]
  obtain ⟨c,cp,N,lower⟩ := FrontBitRates.every_dimension.{0} h L hp (by exact_mod_cast lp) s gap
  refine ⟨c,cp,N,?_⟩
  intro n hn inst D t R Q deadline run
  have hR : R ≤ h*L := by exact_mod_cast deadline.trans clock
  obtain ⟨Ω,m,μ,hμ,alg⟩ := (models R).2 run
  let := m
  let := hμ
  obtain ⟨ask,out,ok⟩ := firstRead_to_original μ alg
  exact lower n hn R hR t μ Q ⟨ask,out,fun A hA => ok A (binary_allowed D hA)⟩

#check deadline_uniform
#print axioms deadline_uniform
end
end Review.Manuscript
