import G4Lower

/-! On fixed polynomial windows the finite table term gives the logarithmic
lower bound, while the usual log n sample bound has matching order. -/
namespace Review.Manuscript.Observed
open Real Filter
noncomputable section

private theorem conf_nonneg {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1/3) :
    0 ≤ log (1/ρ) := log_nonneg ((le_div_iff₀ hp).mpr (by linarith))

theorem window_lower {s0 α : ℝ} (h0 : 0<s0) (h1 : s0<1/2) (ha : 0<α) (hu : α<1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (s ρ : ℝ) (b : ℕ),
      0 < s → s ≤ s0 → 0 < ρ → ρ ≤ 1/3 → (n:ℝ)^(-α)/2 ≤ s →
      reaches n s ρ b → c * target n s ρ ≤ (b:ℝ) := by
  obtain ⟨c,hc,g⟩ := direct_lower h0 h1
  let d := (1-2*α)/2
  have hd : 0 < d := by unfold d; linarith
  have h1d : d ≤ 1 := by unfold d; linarith
  refine ⟨c*d,mul_pos hc hd,?_⟩
  filter_upwards [g,scale_log ha.le hu] with n gl sl
  intro nz s ρ b hs hs0 hp hr hf r
  apply le_trans _ (gl s ρ b hs hs0 hp hr r)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have a := sl s hf
  have t := mul_le_of_le_one_left (conf_nonneg hp hr) h1d
  have k := mul_le_mul_of_nonneg_left (add_le_add a t) (by positivity : 0 ≤ (n:ℝ)/s^2)
  unfold target Thin.paperF
  unfold d at k ⊢
  convert k using 1 <;> ring

theorem compare_cost {n : ℕ} {s ρ β : ℝ} (hn : 4 ≤ n) (hs : 0<s)
    (hp : 0<ρ) (hr : ρ≤1/3) (hb : 0<β) (hb' : β<1/2) (hf : s ≤ (n:ℝ)^(-β)) :
    3000*(n:ℝ)/s^2 * (log n + log (1/ρ)) ≤ (3000/β)*target n s ρ := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have hl : 1 ≤ log n := (le_log_iff_exp_le hpos).mpr (by linarith [exp_one_lt_d9])
  have hb1 : β ≤ 1 := by linarith
  have hsn := log_le_log hs hf
  rw [log_rpow hpos] at hsn
  have hsmall : β*log n ≤ log (1+log n/s^2) := by
    have hlog := log_le_log (by positivity : (0:ℝ) < 1/s^2)
      ((div_le_div_of_nonneg_right hl (sq_nonneg s)).trans
        (le_add_of_nonneg_left zero_le_one))
    rw [log_div one_ne_zero (by positivity),log_one,log_pow] at hlog
    norm_num at hlog
    linarith only [hlog,hsn,mul_nonneg hb.le (by linarith : 0 ≤ log n)]
  have hmin := le_min (mul_le_of_le_one_left (by linarith : 0 ≤ log n) hb1) hsmall
  have hc := mul_le_of_le_one_left (conf_nonneg hp hr) hb1
  have bound := add_le_add hmin hc
  rw [←mul_add] at bound
  apply le_of_mul_le_mul_left _ hb
  rw [←mul_assoc β (3000/β), mul_div_cancel₀ _ hb.ne']
  unfold target
  convert mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 3000*(n:ℝ)/s^2) using 1 <;> ring

#print axioms window_lower
#print axioms compare_cost

end
end Review.Manuscript.Observed

