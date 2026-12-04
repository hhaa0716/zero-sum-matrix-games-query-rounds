import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! The asymptotic step in Appendix K.3. The class count is fixed before the
dimensions tend to infinity. This avoids rounding a moving class parameter. -/
namespace Paper01.ExtensionCheck.RectOneBatchLimit
open Filter
open scoped Topology

private theorem ceil_bound (b K : ℕ) : K * (b ⌈/⌉ K) ≤ b+K := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

/-- A finite, normalized form of the class-counting inequality. The constants
also pay for the K+1 auxiliary rows and K+2 auxiliary columns. -/
theorem fixed_class_bound {N M a b K : ℕ} (hK : 0<K)
    (hN : N = a+K+1) (hM : M = b+K+2)
    (largeN : K*(K+2) ≤ N) (largeM : K*(K+2) ≤ M)
    {p Q : ℝ} (hp : p ≤ 1) (hp0 : 0 ≤ p)
    (count : p * a * b ≤ (a:ℝ) * (b ⌈/⌉ K) + Q) :
    p - 3/(K:ℝ) ≤ Q / ((N:ℝ)*M) := by
  have ek : (0:ℝ)<K := by exact_mod_cast hK
  have en : (N:ℝ)=(a:ℝ)+K+1 := by exact_mod_cast hN
  have em : (M:ℝ)=(b:ℝ)+K+2 := by exact_mod_cast hM
  have npos : (0:ℝ)<N := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have mpos : (0:ℝ)<M := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  have ea : (a:ℝ)≤N := by linarith
  have gapN : (K:ℝ)*((N:ℝ)-a) ≤ N := by
    have h : (K:ℝ)*(K+2) ≤ N := by exact_mod_cast largeN
    rw [en] at h ⊢
    nlinarith
  have gapM : (K:ℝ)*((M:ℝ)-b) ≤ M := by
    have h : (K:ℝ)*(K+2) ≤ M := by exact_mod_cast largeM
    rw [em] at h ⊢
    nlinarith
  have gap : (K:ℝ)*((N:ℝ)*M-(a:ℝ)*b) ≤ 2*((N:ℝ)*M) := by
    nlinarith only [mul_le_mul_of_nonneg_right gapN mpos.le,
      mul_le_mul_of_nonneg_left gapM (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_right ea mpos.le]
  have round : (K:ℝ)*((b ⌈/⌉ K):ℕ) ≤ M := by
    have z : (K:ℝ)*((b ⌈/⌉ K):ℕ) ≤ (b:ℝ)+K := by exact_mod_cast ceil_bound b K
    linarith
  have term : (K:ℝ)*((a:ℝ)*(b ⌈/⌉ K)) ≤ (N:ℝ)*M := by
    nlinarith only [mul_le_mul_of_nonneg_left round (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_right ea mpos.le]
  have scaled := mul_le_mul_of_nonneg_left count ek.le
  have lost : p*((K:ℝ)*((N:ℝ)*M-(a:ℝ)*b)) ≤ 2*((N:ℝ)*M) := by
    have z := mul_le_mul_of_nonneg_left gap hp0
    have z' := mul_le_mul_of_nonneg_right hp (show 0≤2*((N:ℝ)*M) by positivity)
    linarith
  apply (le_div_iff₀ (mul_pos npos mpos)).2
  apply (mul_le_mul_iff_of_pos_left ek).mp
  field_simp
  nlinarith only [scaled,lost,term]

/-- If an expected budget has the full-read upper bound and satisfies the
finite binary lower bound along every sufficiently precise dimension, its
normalized value tends to the success probability. -/
theorem value_ratio {p : ℝ} (hp : 0≤p) (hp' : p≤1)
    (N M : ℕ → ℕ) (s Q : ℕ → ℝ)
    (hN : Tendsto N atTop atTop) (hM : Tendsto M atTop atTop)
    (hs : Tendsto s atTop (𝓝 0))
    (upper : ∀ᶠ i in atTop, Q i ≤ p*((N i:ℝ)*M i))
    (count : ∀ i K a b : ℕ, 0<K → N i = a+K+1 → M i = b+K+2 →
      s i*(2*(K:ℝ)+1)^2<1 → p*a*b ≤ (a:ℝ)*(b ⌈/⌉ K) + Q i) :
    Tendsto (fun i => Q i / ((N i:ℝ)*M i)) atTop (𝓝 p) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨K, hK⟩ := exists_nat_gt (3/(p-l))
    have pos : 0<p-l := sub_pos.mpr hl
    have hKpos : (0:ℝ)<K := lt_trans (by positivity : 0<3/(p-l)) hK
    have sep : l < p - 3/(K:ℝ) := by
      have hprod := (div_lt_iff₀ pos).mp hK
      have hdiv : 3/(K:ℝ)<p-l := (div_lt_iff₀ hKpos).2 (by linarith)
      linarith
    have kpos : 0<K := by exact_mod_cast hKpos
    have dim : K+2 ≤ K*(K+2) := by
      simpa using Nat.mul_le_mul_right (K+2) kpos
    have prec : ∀ᶠ i in atTop, s i < 1/(2*(K:ℝ)+1)^2 :=
      (tendsto_order.1 hs).2 _ (by positivity)
    filter_upwards [hN.eventually_ge_atTop (K*(K+2)), hM.eventually_ge_atTop (K*(K+2)), prec]
      with i hn hm hprec
    have eN : N i = (N i - (K+1))+K+1 := by have := dim.trans hn; omega
    have eM : M i = (M i - (K+2))+K+2 := by have := dim.trans hm; omega
    exact sep.trans_le (fixed_class_bound kpos eN eM hn hm hp' hp
      (count i K _ _ kpos eN eM ((lt_div_iff₀ (by positivity)).mp hprec)))
  · intro u hu
    filter_upwards [upper, hN.eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with i h hn hm
    have np : (0:ℝ)<N i := by exact_mod_cast hn
    have mp : (0:ℝ)<M i := by exact_mod_cast hm
    exact ((div_le_iff₀ (mul_pos np mp)).2 h).trans_lt hu

#print axioms fixed_class_bound
#print axioms value_ratio
end Paper01.ExtensionCheck.RectOneBatchLimit
