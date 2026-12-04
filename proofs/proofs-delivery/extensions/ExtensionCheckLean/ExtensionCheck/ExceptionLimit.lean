import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform finite remainder for the two cost estimates of the degree exception. -/
namespace Paper01.Graph.ExceptionLimit

theorem finite_error {p d n h b Q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 ≤ d)
    (hh : 1 ≤ h) (hn : h ≤ n) (hb : 1 ≤ b)
    (lower : (b+1)/(2*b)*(p*((n-d)*h)-1) ≤ Q)
    (upper : Q ≤ p*n*(d+1+h*(b+1)/(2*b)+1/2)) :
    |Q/(n*h) - p*((b+1)/(2*b))| ≤ (d+2)/h := by
  let c := (b+1)/(2*b)
  have bp : 0 < 2*b := by linarith
  have hpos : 0 < h := by linarith
  have npos : 0 < n := by linarith
  have hc0 : 0 ≤ c := div_nonneg (by linarith) bp.le
  have hc : c ≤ 1 := (div_le_iff₀ bp).2 (by linarith)
  have hpc : c*p ≤ 1 := (mul_le_mul_of_nonneg_right hc hp).trans (by simpa using hp1)
  have hloss : c*p*(d*h) + c ≤ (d+2)*n := by
    calc
      _ ≤ d*h + 1 := add_le_add (by simpa using mul_le_mul_of_nonneg_right hpc (mul_nonneg hd hpos.le)) hc
      _ ≤ d*n + 2*n := add_le_add (mul_le_mul_of_nonneg_left hn hd) (by linarith)
      _ = _ := by ring
  change c*(p*((n-d)*h)-1) ≤ Q at lower
  have hgain : p*(d+1+1/2) ≤ d+2 := by
    calc
      _ ≤ 1*(d+1+1/2) := mul_le_mul_of_nonneg_right hp1 (by linarith)
      _ ≤ _ := by linarith
  have up' : Q ≤ p*n*(d+1+h*c+1/2) := by simpa only [c, mul_div_assoc] using upper
  have L : p*c*(n*h) - (d+2)*n ≤ Q := by nlinarith only [lower, hloss]
  have H : Q ≤ p*c*(n*h) + (d+2)*n := by
    nlinarith only [up', mul_le_mul_of_nonneg_right hgain npos.le]
  change |Q/(n*h)-p*c| ≤ (d+2)/h
  refine abs_le.mpr ⟨?_, ?_⟩
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ (mul_pos npos hpos)).2
    field_simp
    nlinarith only [L]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (mul_pos npos hpos)).2
    field_simp
    nlinarith only [H]

/-- The threshold for h is independent of n and of the batch limit b. -/
theorem uniform_limit (d p : ℝ) (hd : 0 ≤ d) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ n h b Q : ℝ, H ≤ h → h ≤ n → 1 ≤ b →
      (b+1)/(2*b)*(p*((n-d)*h)-1) ≤ Q →
      Q ≤ p*n*(d+1+h*(b+1)/(2*b)+1/2) →
      |Q/(n*h)-p*((b+1)/(2*b))| < ε := by
  intro ε hε
  obtain ⟨H, hH⟩ := exists_nat_gt (max 1 ((d+2)/ε))
  refine ⟨H, ?_⟩
  intro n h b Q hsort hn hb lower upper
  have h1 : (1:ℝ) ≤ h := (le_max_left _ _).trans ((le_of_lt hH).trans hsort)
  have h2 : (d+2)/ε < h := (le_max_right _ _).trans_lt (hH.trans_le hsort)
  have he := (div_lt_iff₀ hε).mp h2
  have hbnd : (d+2)/h < ε := (div_lt_iff₀ (by linarith)).2 (by linarith)
  exact (finite_error hp hp1 hd h1 hn hb lower upper).trans_lt hbnd

#print axioms finite_error
#print axioms uniform_limit
end Paper01.Graph.ExceptionLimit


