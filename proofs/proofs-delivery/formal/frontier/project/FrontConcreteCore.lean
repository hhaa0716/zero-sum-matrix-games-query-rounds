import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Integer parameters on the curve of precision 1/k² and exponent surplus 1/k. -/
namespace Paper01.FrontConcreteCore

theorem parameters (k : ℕ) (hk : 3 ≤ k) :
    let h := Nat.sqrt (k/2)
    let L := k-1
    0<h ∧ 2≤L ∧ 1/(k:ℝ)<1/(L:ℝ) ∧
      1/(k:ℝ)^2 < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) := by
  let h := Nat.sqrt (k/2)
  let L := k-1
  have hh : 0 < h := Nat.le_sqrt.mpr (by dsimp [h]; omega)
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hpred : L+1 = k := by dsimp [L]; omega
  have sq : h*h ≤ k/2 := Nat.sqrt_le _
  have doubleSq : 2*(h*h) ≤ k := by omega
  have hlt : 2*h < k := by
    by_contra! hn
    have sqr := Nat.mul_le_mul hn hn
    nlinarith only [sqr, doubleSq, Nat.mul_le_mul_right k hk, hk]
  have bound : 2*h*(h*L+1) < k*k := by
    have prod := Nat.mul_le_mul_right L doubleSq
    nlinarith only [prod,hlt,congrArg (k*·) hpred]
  refine ⟨hh,hL,one_div_lt_one_div_of_lt (by exact_mod_cast (show 0<L by omega))
    (by exact_mod_cast (show L<k by omega)),?_⟩
  have big : 2*(h:ℝ)*((h:ℝ)*L+1) < (k:ℝ)*(k:ℝ) := by exact_mod_cast bound
  have head : 0 < (h:ℝ) := by exact_mod_cast hh
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [big])

end Paper01.FrontConcreteCore
