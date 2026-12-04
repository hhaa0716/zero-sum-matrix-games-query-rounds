import Mathlib.Tactic

/-! Arithmetic for the hidden terminal construction. On dimensions
`n = N^(10*r)`, the last visible set has size `t = N^(8*r)`. The random
auxiliary class has `m = N^(5*r)` rows and masking probability
`p = N^(-4*r)`. Real parameters below also cover their natural-number
specializations without losses from rounding. -/
namespace Paper01.GuardNoiseRisk

def dimension (N : ℝ) (r : ℕ) : ℝ := (N^r)^10
def terminalWidth (N : ℝ) (r : ℕ) : ℝ := (N^r)^8
def auxiliaryRows (N : ℝ) (r : ℕ) : ℝ := (N^r)^5
noncomputable def noise (N : ℝ) (r : ℕ) : ℝ := 1/(N^r)^4

/-- The natural nested-column schedule has exact successive ratio 1/N². -/
theorem layer_ratio {N : ℝ} (hN : 0 < N) {r a : ℕ} (ha : a < r) :
    N^(10*r-2*(a+1)) / N^(10*r-2*a) = 1/N^2 := by
  have he : 10*r-2*a = (10*r-2*(a+1))+2 := by omega
  rw [he, pow_add]
  field_simp

theorem markov_ratio {N : ℝ} (hN : 0 < N) (r : ℕ) :
    (auxiliaryRows N r / dimension N r) / noise N r = 1/N^r := by
  have hx : 0 < N^r := pow_pos hN _
  unfold auxiliaryRows dimension noise
  generalize h : N^r = x at *
  field_simp

theorem terminal_risk {N : ℝ} (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) :
    (noise N r + auxiliaryRows N r / dimension N r) / terminalWidth N r ≤
      2 / (dimension N r * N^2) := by
  let x := N^r
  have hxN : N ≤ x := le_self_pow₀ hN hr.ne'
  have hx : 1 ≤ x := hN.trans hxN
  have hx0 : 0 < x := by linarith
  have hN0 : 0 < N := by linarith
  change (1/x^4 + x^5/x^10) / x^8 ≤ 2/(x^10 * N^2)
  calc
    _ = (1 + x)/(x^13) := by field_simp; ring
    _ ≤ (2*x)/(x^13) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _ = 2/(x^10*x^2) := by field_simp
    _ ≤ 2/(x^10*N^2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0.le hxN 2) (by positivity)

theorem risk_budget {N : ℝ} (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r)
    (hn : 2*(r:ℝ) ≤ dimension N r) (Q P : ℝ) (hQ : 0 ≤ Q)
    (hbudget : Q ≤ dimension N r * N)
    (hP : P ≤ (2*(r:ℝ)/((dimension N r-r)*N^2)) +
      (noise N r + auxiliaryRows N r / dimension N r)/terminalWidth N r) :
    Q*P ≤ (4*(r:ℝ)+2)/N := by
  have hN0 : 0 < N := by linarith
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hn' : 0 < dimension N r := by linarith
  have hdiff : 0 < dimension N r - r := by linarith
  have ordinary : 2*(r:ℝ)/((dimension N r-r)*N^2) ≤
      4*(r:ℝ)/(dimension N r*N^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (by positivity : 0 ≤ (r:ℝ)*N^2) (sub_nonneg.mpr hn)]
  have hP' : P ≤ (4*(r:ℝ)+2)/(dimension N r * N^2) := by
    rw [add_div]
    exact hP.trans (add_le_add ordinary (terminal_risk hN hr))
  calc
    _ ≤ Q*((4*(r:ℝ)+2)/(dimension N r*N^2)) := mul_le_mul_of_nonneg_left hP' hQ
    _ ≤ (dimension N r*N)*((4*(r:ℝ)+2)/(dimension N r*N^2)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by field_simp

#print axioms layer_ratio
#print axioms markov_ratio
#print axioms terminal_risk
#print axioms risk_budget
end Paper01.GuardNoiseRisk
