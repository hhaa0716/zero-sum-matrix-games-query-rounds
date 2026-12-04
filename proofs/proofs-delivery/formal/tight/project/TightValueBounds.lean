import TightGeneralParams

/-! Assemble the two budget regimes with a single dimension threshold,
chosen independently of the requested accuracy. -/
namespace Paper01.TightValueBounds
open Filter
open TightGeneralParams
noncomputable section

abbrev Result (P : ℕ → ℝ → ℕ → ℕ → Prop) (n : ℕ) (s : ℝ) : Prop :=
  ∃ R Q : ℕ, P n s R Q ∧ (R:ℝ) ≤ 2050/s ∧
    (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*Real.log n/s^2)

theorem assemble (P : ℕ → ℝ → ℕ → ℕ → Prop)
    (full : ∀ n, 0 < n → ∀ s : ℝ, 0 ≤ s → P n s 1 (n^2))
    (simulate : ∀ n, 24 ≤ n → 1 ≤ x n → ∀ s : ℝ, 0 < s → s ≤ 1 →
      P n s (rounds s) (paid n s)) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 < s → s ≤ 1 → Result P n s := by
  have hx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [resources, hx.eventually_ge_atTop 1, eventually_ge_atTop 24]
    with n cost large hn
  intro s hs hs1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases fits : (n:ℝ)^2 ≤ 6150*n*Real.log n/s^2
  · refine ⟨1,n^2,full n (by omega) s hs.le, ?_, ?_⟩
    · norm_num
      exact (le_div_iff₀ hs).2 (by linarith)
    · push_cast
      exact le_min le_rfl fits
  · have xp : 0 ≤ x n := (show 1 ≤ x n from large).trans' zero_le_one
    have room : x n*(t s)^2 ≤ n := by
      by_contra! bad
      apply fits
      have eq : 6150*n*Real.log n/s^2 = (6150*n)*(x n*(t s)^2) := by
        unfold x t
        field_simp [ne_of_gt hs]
      rw [eq, pow_two]
      calc
        _ ≤ (n:ℝ)*(x n*(t s)^2) := mul_le_mul_of_nonneg_left bad.le hn0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg xp (sq_nonneg _))
    obtain ⟨hr,hq⟩ := cost s hs hs1 room
    exact ⟨_,_,simulate n hn large s hs hs1,hr,le_min (hq.trans (le_of_not_ge fits)) hq⟩

end
end Paper01.TightValueBounds
