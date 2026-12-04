import DiagonalDraws
import DiagonalConfidence

/-! The exact rounded finite sample counts of the second phase, with a
common dimension-independent coefficient. -/
namespace Paper01.DiagActualDraws
open Filter DiagParams
noncomputable section

def C : ℝ := 3000000 * 64^3

theorem finite {n : ℕ} (hn : 4 ≤ n) (hx : 1 ≤ L n)
    (ha : 0 ≤ a n) (ha1 : a n ≤ 1) (hcap : (n:ℝ) ^ a n = (L n)^(1/4:ℝ))
    (hd : 0 < delta n) (hi : (delta n)⁻¹ ≤ 64 * L n)
    (hξ : -Real.log (xi n) ≤ L n) :
    (d n:ℝ) ≤ C*(L n)^(1/4:ℝ)*(L n)^5 ∧
    (l n:ℝ) ≤ C*(n:ℝ)^(1/4:ℝ)*(L n)^5 ∧
    (k n:ℝ) ≤ C*(L n)^3 := by
  have sm := DiagonalDraws.finite hn hx ha ha1 hd (H:=64) (by norm_num) hi hξ
  have lg := DiagonalDraws.finite hn hx (b:=(1/4:ℝ)) (by norm_num) (by norm_num)
    hd (H:=64) (by norm_num) hi hξ
  refine ⟨?_, lg.1, ?_⟩
  · simpa only [d, L, C, hcap] using sm.1
  · apply sm.2.trans
    change 6*64^2*(L n)^3 ≤ C*(L n)^3
    exact mul_le_mul_of_nonneg_right (by norm_num [C]) (pow_nonneg (by linarith) _)

theorem eventual :
    ∃ C : ℝ, 1400 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (d n:ℝ) ≤ C*(L n)^(1/4:ℝ)*(L n)^5 ∧
      (l n:ℝ) ≤ C*(n:ℝ)^(1/4:ℝ)*(L n)^5 ∧
      (k n:ℝ) ≤ C*(L n)^3 := by
  refine ⟨C, by norm_num [C], ?_⟩
  filter_upwards [eventually_ge_atTop 4, DiagParameter.bounds,
    DiagonalConfidence.actual] with n hn h hξ
  exact finite hn h.large h.apos.le (h.amax.trans (by norm_num)) h.cap h.tol h.invtol hξ

end
end Paper01.DiagActualDraws
