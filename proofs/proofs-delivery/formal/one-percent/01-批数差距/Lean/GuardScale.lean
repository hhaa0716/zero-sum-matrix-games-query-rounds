import GuardReplay
import NearExpectedRates

/-! Shift the depth-`r+1` rounded schedule by one layer. The guard uses its
first proper prefix, and the `r` old shells use the remaining prefixes. -/

namespace Paper01.GuardScale
open NearAsymptotics NearExpectedRates

noncomputable section

def k (n r : ℕ) : ℕ := size n (r+1) 1

def t (n r : ℕ) : ℕ → ℕ
  | 0 => n
  | a+1 => size n (r+1) (a+2)

variable {n r : ℕ} {c : ℝ}

theorem sizes_eq (n r a : ℕ) :
    GuardReplay.sizes (k n r) (t n r) a = size n (r+1) (a+1) := by
  cases a <;> rfl

theorem thresholds (dim : Dimension n (r+1) c) (hr : 0 < r) :
    NearBoards.Thresholds n r (t n r) := by
  have fit := dim.fit
  refine ⟨hr, by omega, rfl, ?_, ?_⟩
  · cases r with
    | zero => omega
    | succ a => exact dim.thresholds.last
  · intro a ha
    cases a with
    | zero =>
      change size n (r+1) 2 < n
      exact ((dim.thresholds.drop 1 (by omega)).trans
        (dim.thresholds.drop 0 (by omega))).trans_eq dim.thresholds.start
    | succ a => exact dim.thresholds.drop (a+2) (by omega)

theorem inner (dim : Dimension n (r+1) c) (hr : 0 < r) : t n r 1 < k n r :=
  dim.thresholds.drop 1 (by omega)

theorem fit (dim : Dimension n (r+1) c) : k n r ≤ n := by
  exact (dim.thresholds.drop 0 (by omega)).le.trans_eq dim.thresholds.start

private theorem factor (dim : Dimension n (r+1) c) (m : ℕ) (hm : n-(r+1) ≤ m) :
    (r:ℝ)/m ≤ ((r+1:ℕ):ℝ)/((n-(r+1):ℕ):ℝ) := by
  have hfit := dim.fit
  apply div_le_div₀ (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.le_succ r)
    (by exact_mod_cast (show 0 < n-(r+1) by omega))
    (by exact_mod_cast hm)

theorem first (dim : Dimension n (r+1) c) :
    (r:ℝ)*k n r/(n*n) ≤ collision n (r+1) := by
  have step := dim.ratios 0 (by omega)
  rw [size_zero] at step
  refine le_trans ?_ step
  calc
    _ = (r:ℝ)/n * (k n r:ℝ) / n := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor dim n (by omega)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem ratios (dim : Dimension n (r+1) c) (a : ℕ) (ha : a < r) :
    (r:ℝ)/((n-r:ℕ):ℝ) * (GuardReplay.sizes (k n r) (t n r) (a+1):ℝ) /
      (GuardReplay.sizes (k n r) (t n r) a:ℝ) ≤ collision n (r+1) := by
  rw [sizes_eq, sizes_eq]
  refine le_trans ?_ (dim.ratios (a+1) (by omega))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (factor dim (n-r) (by omega)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem tail (dim : Dimension n (r+1) c) (hr : 0 < r) :
    1/(c*(GuardReplay.sizes (k n r) (t n r) (r-1):ℝ)) ≤ 1/2 := by
  rw [sizes_eq, show r-1+1 = (r+1)-1 by omega]
  exact dim.tail

#print axioms thresholds
#print axioms first
#print axioms ratios
#print axioms tail
end
end Paper01.GuardScale
