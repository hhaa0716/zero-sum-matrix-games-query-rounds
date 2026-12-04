import GuardGeometry
import PairFiniteInput

/-! Conditional geometry rates at the power dimensions for 99 shells. -/
namespace Paper01.GuardGeometryScale
open PairScale
variable {N : ℕ}
set_option exponentiation.threshold 10000

theorem shape (hN : 2 ≤ N) : Geo.Shape (n N) 99 (t N 0) (t N) := by
  have h := PairFiniteInput.parameters hN
  exact ⟨by decide, h.distinct, h.core.le, h.terminal, PairFiniteInput.shellNested hN⟩

theorem first (hN : 2 ≤ N) :
    99 * (t N 0:ℝ) / ((n N:ℝ) * n N) ≤ 198 * atom N := by
  have hr := (PairFiniteInput.parameters hN).distinct
  have bound : (99:ℝ)/(n N:ℝ) ≤ 99/((n N-99:ℕ):ℝ) :=
    div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast (show 0 < n N-99 by omega))
      (by exact_mod_cast Nat.sub_le (n N) 99)
  refine le_trans ?_ (PairScale.early hN)
  calc
    _ = 99/(n N:ℝ) * (t N 0:ℝ) / n N := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem ratios (hN : 2 ≤ N) (a : ℕ) (ha : a < 99) :
    (99:ℝ) / ((n N - 99:ℕ):ℝ) * (GuardReplay.sizes (t N 0) (t N) (a+1):ℝ) /
      (GuardReplay.sizes (t N 0) (t N) a:ℝ) ≤ 198 * atom N := by
  simpa only [PairShell.sizes_self] using PairScale.shell hN ha

theorem rect (hN : 2 ≤ N) :
    (m N:ℝ)/n N * (t N 99:ℝ) /
      (GuardReplay.sizes (t N 0) (t N) (99-1):ℝ) ≤ atom N := by
  change (m N:ℝ)/n N * (u N:ℝ) / (topWidth N:ℝ) ≤ atom N
  calc
    _ = (m N:ℝ)*u N/((n N:ℝ)*topWidth N) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := (PairScale.tail_rates hN).1

theorem noise (hN : 2 ≤ N) :
    (1/(d N:ℝ)) / (GuardReplay.sizes (t N 0) (t N) (99-1):ℝ) ≤ atom N := by
  change (1/(d N:ℝ))/(topWidth N:ℝ) ≤ atom N
  rw [div_div]
  exact (PairScale.tail_rates hN).2.1

theorem final_rate (hN : 2 ≤ N) : (g N:ℝ)/n N/(t N 99:ℝ) ≤ atom N := by
  rw [div_div]
  exact (PairScale.tail_rates hN).2.2

theorem combined (hN : 2 ≤ N) :
    198 * atom N + (m N:ℝ)/n N * (t N 99:ℝ) / (GuardReplay.sizes (t N 0) (t N) (99-1):ℝ)
      + (g N:ℝ)/n N/(t N 99:ℝ)
      + (1/(d N:ℝ))/(GuardReplay.sizes (t N 0) (t N) (99-1):ℝ) ≤ envelope N := by
  unfold envelope
  linarith only [rect hN, final_rate hN, noise hN]

#print axioms shape
#print axioms first
#print axioms ratios
#print axioms combined
end Paper01.GuardGeometryScale
