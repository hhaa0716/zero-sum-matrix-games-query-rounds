import Q5Table

namespace Review
open Real Filter Thin Complexity BinaryReduction.WholeWindow
noncomputable section
namespace Rows
variable {n : ℕ} {s α : ℝ}

theorem logarithmic : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
    Row n D (1/log n) c (n*(log n)^2*log (log n)) (log n) := by
  obtain ⟨c,hc,h⟩ := regime
  refine ⟨c,hc,?_⟩
  filter_upwards [h,largeLog,logs_fit] with n hr hx hn
  intro nz D
  let x := log n
  change 16 ≤ x at hx
  have xp : 0<x := by linarith
  have x1 : 1≤x := by linarith
  have a : x^3 ≤ (n:ℝ) :=
    (pow_le_pow_right₀ x1 (by decide : 3 ≤ 16)).trans hn
  have b : x ≤ min ((n:ℝ)*(1/x)^2) (x/(1/x)^2) := by
    rw [div_pow,one_pow,←div_eq_mul_one_div,div_div_eq_mul_div,div_one]
    exact le_min ((le_div_iff₀ (by positivity)).mpr (by linarith))
      (le_mul_of_one_le_right xp.le (one_le_pow₀ x1))
  have d : 1+min ((n:ℝ)*(1/x)^2) (x/(1/x)^2) ≤ x^4 := by
    calc
      _ ≤ 1+x/(1/x)^2 := add_le_add le_rfl (min_le_right _ _)
      _ = 1+x^3 := by field_simp
      _ ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_right hx (show 0≤x^3 by positivity), (show 1 ≤ x^3 from one_le_pow₀ x1)]
  have l := log_le_log xp (b.trans (show min ((n:ℝ)*(1/x)^2) (x/(1/x)^2) ≤
    1+min ((n:ℝ)*(1/x)^2) (x/(1/x)^2) by linarith))
  have u := log_le_log (by linarith : 0<1+min ((n:ℝ)*(1/x)^2) (x/(1/x)^2)) d
  rw [Real.log_pow] at u
  push_cast at u
  have e : RangeProof.F n (1/x) = n*x^2*log (1+min ((n:ℝ)*(1/x)^2) (x/(1/x)^2)) := by
    unfold RangeProof.F RangeProof.D
    change (n:ℝ)/(1/x)^2*log (1+min ((n:ℝ)*(1/x)^2) (x/(1/x)^2)) = _
    rw [show (n:ℝ)/(1/x)^2=n*x^2 by field_simp]
  have hi : RangeProof.F n (1/x) ≤ 4*(n*x^2*log x) := by
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ)*x^2 by positivity)]
  have v := hr D (1/x) (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith))
  obtain ⟨R,alg,batches⟩ := v.2
  refine ⟨?_,R,alg.more ?_,batches.trans_eq (by change (10:ℝ)^10/(1/x)=10^10*x; field_simp)⟩
  · rw [← mul_one c]
    refine compare hc v ?_ hi
    rw [one_mul,e]
    exact mul_le_mul_of_nonneg_left l (by positivity)
  · rw [notation_eq] at hi
    change (10:ℝ)^17*(n*paperF n (1/x)) ≤ 4*10^17*(n*x^2*log x)
    linarith only [hi]

#print axioms logarithmic

theorem quadratic {C : ℝ} (hC : 0<C) : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ [NeZero n], ∀ D s, 0<s → s≤C/√(n:ℝ) →
    TwoSided n D s c ((n:ℝ)^2) ∧ Exact n D s 1 ((n:ℝ)^2) := by
  obtain ⟨c,hc,h⟩ := regime
  refine ⟨c*(1/(2*(1+C^2))),by positivity,?_⟩
  filter_upwards [h,largeLog,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((4*C)^2))] with n hr hl hn
  intro nz D s hs ht
  have np : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos n)
  have root : 4*C ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by positivity) np.le]; exact hn
  have a : s≤1/4 := ht.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  have cap : n*s^2 ≤ 1+C^2 := by
    have sq := pow_le_pow_left₀ (show 0 ≤ s*√(n:ℝ) by positivity)
      ((le_div_iff₀ (by positivity)).mp ht) 2
    rw [mul_pow,Real.sq_sqrt np.le] at sq
    linarith
  have b := RangeProof.sat (le_add_of_nonneg_right (sq_nonneg C)) (by linarith) hs
    (by linarith) cap
  refine ⟨compare hc (hr D s hs a) ?_ ?_,everything D hs⟩
  · rw [one_div,inv_mul_le_iff₀ (by positivity)]
    exact b
  · have p : 0 < 1+RangeProof.D n s := by
      have : 0≤log n := by linarith
      unfold RangeProof.D
      positivity
    have u : log (1+RangeProof.D n s) ≤ n*s^2 := by
      have hh : RangeProof.D n s ≤ n*s^2 := min_le_left _ _
      linarith [log_le_sub_one_of_pos p]
    unfold RangeProof.F
    calc
      _ ≤ (n:ℝ)/s^2*(n*s^2) := mul_le_mul_of_nonneg_left u (by positivity)
      _ = (n:ℝ)^2 := by field_simp
      _ ≤ _ := by nlinarith

#print axioms quadratic
end Rows
end
end Review

