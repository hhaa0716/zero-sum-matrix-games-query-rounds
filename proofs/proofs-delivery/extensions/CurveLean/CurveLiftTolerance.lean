import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace Paper01.CurveLiftTolerance
noncomputable section

/-- Rounding down to this denominator leaves room for both errors when the
virtual algorithm is run at half its inverse-log accuracy. -/
def phases (n : ℕ) : ℕ := ⌈8 * Real.log n⌉₊

theorem budget {n : ℕ} (hn : 1 ≤ Real.log (n:ℝ)) :
    1 ≤ phases n ∧ 0 < Real.log ((n * phases n : ℕ) : ℝ) ∧
    (1/(2*Real.log ((n * phases n : ℕ) : ℝ)))/2 + 1/(phases n : ℝ)
      ≤ 1/(2*Real.log (n:ℝ)) ∧
    1/(2*Real.log ((n * phases n : ℕ) : ℝ)) + 2/(phases n : ℝ)
      ≤ 1/Real.log (n:ℝ) := by
  set x := Real.log (n:ℝ)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hn
  have hd : 8*x ≤ (phases n:ℝ) := Nat.le_ceil _
  have hd1 : 1 ≤ phases n := by exact_mod_cast (show (1:ℝ) ≤ (phases n:ℝ) by linarith)
  have nz : (0:ℝ) < n := by
    by_contra! h
    have : (n:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    simp [x,this] at hx
  have nm : n ≤ n * phases n := by simpa using Nat.mul_le_mul_left n hd1
  have log_le : x ≤ Real.log ((n * phases n : ℕ) : ℝ) :=
    Real.log_le_log nz (by exact_mod_cast nm)
  have xp : 0 < Real.log ((n * phases n : ℕ) : ℝ) := hx.trans_le log_le
  have virtual_le : 1/(2*Real.log ((n * phases n : ℕ) : ℝ)) ≤ 1/(2*x) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have round_le : 1/(phases n : ℝ) ≤ 1/(8*x) := one_div_le_one_div_of_le (by positivity) hd
  refine ⟨hd1,xp,?_,?_⟩
  · calc
      _ ≤ (1/(2*x))/2 + 1/(8*x) := by gcongr
      _ ≤ _ := by field_simp; linarith
  · have scale : 2/(phases n:ℝ) ≤ 2*(1/(8*x)) := by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left round_le (by norm_num : (0:ℝ) ≤ 2)
    calc
      _ ≤ 1/(2*x) + 2*(1/(8*x)) := add_le_add virtual_le scale
      _ ≤ _ := by field_simp; linarith

#print axioms budget
end
end Paper01.CurveLiftTolerance
