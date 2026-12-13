import Printed20
import M5TheoremOne

/-! The maximal order of the query ratio holds throughout each
    polynomial band with exponents bounded away from 0 and 1/2.
    Both endpoints are included. -/
namespace Review.Manuscript.Printed
open Real Filter Complexity BinaryReduction.WholeWindow
noncomputable section

/-- Both arguments of the minimum are at least n^(2β). -/
theorem band_min {n : ℕ} {s β : ℝ}
    (pn : 0 < (n:ℝ)) (hl : 1 ≤ log n)
    (lo : (n:ℝ)^(-(1/2-β)) ≤ s) (hi : s ≤ (n:ℝ)^(-β)) :
    (n:ℝ)^(2*β) ≤ min (n*s^2) (log n/s^2) := by
  have hs := lt_of_lt_of_le (rpow_pos_of_pos pn _) lo
  have pl : 0 < log n := by linarith
  have a := log_le_log (rpow_pos_of_pos pn _) lo
  have b := log_le_log hs hi
  rw [log_rpow pn] at a b
  apply le_min
  · apply (log_le_log_iff (rpow_pos_of_pos pn _) (by positivity)).mp
    rw [log_rpow pn,log_mul pn.ne' (by positivity),log_pow]
    norm_num
    linarith only [a]
  · apply (log_le_log_iff (rpow_pos_of_pos pn _) (by positivity)).mp
    rw [log_rpow pn,log_div pl.ne' (by positivity),log_pow]
    norm_num
    linarith only [b, log_nonneg hl]

/-- Absolute c,C. The threshold dimension may depend on β. The first
    conjunct certifies nonemptiness, including the endpoint β = 1/4. -/
theorem ratio_band :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : ℝ, 0 < β → β ≤ 1/4 →
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (n:ℝ)^(-(1/2-β)) ≤ (n:ℝ)^(-β) ∧
      ∀ D t, (t = .gap ∨ t = .both) → ∀ s : ℝ,
        (n:ℝ)^(-(1/2-β)) ≤ s → s ≤ (n:ℝ)^(-β) →
        c * β * log n ≤ Q n D t s / Q n D .value s ∧
        Q n D t s / Q n D .value s ≤ C * log n := by
  obtain ⟨d,hd,u⟩ := strategies (by norm_num : (0:ℝ)<1/4) (by norm_num)
  obtain ⟨_,C,_,hC,v⟩ := maximum_separation
  refine ⟨2*d/3000003,C,by positivity,hC,?_⟩
  intro β hb hb4
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [u,v,logs.eventually (eventually_ge_atTop (3/β)),
    eventually_ge_atTop (2:ℕ)] with n hU hV lg n2
  intro nz
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have pn : 0 < (n:ℝ) := by linarith
  have big : 3 ≤ log n * β := (div_le_iff₀ hb).mp lg
  have hl : 1 ≤ log n := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_right h hb,big,hb4]
  refine ⟨Real.rpow_le_rpow_of_exponent_le one (by linarith),?_⟩
  intro D t ht s lo hi
  have hs := lt_of_lt_of_le (rpow_pos_of_pos pn _) lo
  have h4 : s ≤ 1/4 := by
    refine hi.trans ?_
    rw [Real.rpow_def_of_pos pn,mul_neg,exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (log n * β)])
  have hu : s < 1 := by linarith
  refine ⟨?_,(hV D t ht).2.2.2.2.2 s hs hu⟩
  have l : 2*β*log n ≤ log (1+min (n*s^2) (log n/s^2)) := by
    have z := log_le_log (rpow_pos_of_pos pn _) ((band_min pn hl lo hi).trans
      (le_add_of_nonneg_left zero_le_one))
    rwa [log_rpow pn] at z
  have low : d*(n*Thin.paperF n s) ≤ Q n D t s := ((hU D s hs h4).1 t ht).1
  obtain ⟨lowerV,upperV⟩ := estimate sandwich hs hu D n
  have pos : 0 < Q n D .value s :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<n/3) lowerV
  have pl : 0 < log n := by linarith
  apply (le_div_iff₀ pos).mpr
  calc
    _ ≤ 2*d/3000003 * β * log n * (3000003*(n/s^2)) :=
      mul_le_mul_of_nonneg_left
        (upperV.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) (by positivity)
    _ = d * ((n/s^2)*(2*β*log n)) := by ring
    _ ≤ d * (n*Thin.paperF n s) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (n:ℝ)/s^2)).trans_eq ?_
      unfold Thin.paperF
      ring
    _ ≤ _ := low

#check ratio_band
#print axioms band_min
#print axioms ratio_band
end
end Review.Manuscript.Printed
