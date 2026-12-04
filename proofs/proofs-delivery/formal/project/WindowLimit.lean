import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Scaling the integer five-batch window by the positive precision. -/
namespace BinaryReduction.WindowLimit

open Filter
open scoped Topology

/-- Rounding the two endpoints costs at most `2*s` below and `5*s` above. -/
theorem scaled_bounds (s : ℝ) (hs : 0 < s) (b : ℕ)
    (lo : 2 * ⌈1/s⌉₊ - 2 ≤ b) (hi : b ≤ 2 * ⌈1/s⌉₊ + 3) :
    2 - 2*s ≤ s * b ∧ s * b ≤ 2 + 5*s := by
  have loNat : 2 * ⌈1/s⌉₊ ≤ b + 2 := by omega
  have loReal : 2 * (⌈1/s⌉₊ : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast loNat
  have hiReal : (b : ℝ) ≤ 2 * (⌈1/s⌉₊ : ℝ) + 3 := by exact_mod_cast hi
  have ceilLower := Nat.le_ceil (1/s)
  have ceilUpper := Nat.ceil_lt_add_one (show 0 ≤ 1/s by positivity)
  have twice : (2 : ℝ)/s = 2 * (1/s) := by ring
  have a : 2/s ≤ (b : ℝ) + 2 := by rw [twice]; linarith
  have c : (b : ℝ) - 5 ≤ 2/s := by rw [twice]; linarith
  constructor
  · nlinarith [(div_le_iff₀ hs).mp a]
  · nlinarith [(le_div_iff₀ hs).mp c]

/-- An integer batch count in the five-batch window has leading coefficient two.
The window is required only for the precisions where the lower bound applies. -/
theorem coefficient_two (B : ℝ → ℕ)
    (window : ∀ s : ℝ, 0 < s → s < 1/4 →
      2 * ⌈1/s⌉₊ - 2 ≤ B s ∧ B s ≤ 2 * ⌈1/s⌉₊ + 3) :
    Tendsto (fun s : ℝ => s * (B s : ℝ)) (𝓝[>] 0) (𝓝 2) := by
  have bounds : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      2 - 2*s ≤ s * (B s : ℝ) ∧ s * (B s : ℝ) ≤ 2 + 5*s := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/4 by norm_num)] with s hs
    obtain ⟨lo, hi⟩ := window s hs.1 hs.2
    exact scaled_bounds s hs.1 (B s) lo hi
  have atZero : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun s : ℝ => 2 - 2*s)
    (h := fun s : ℝ => 2 + 5*s) ?_ ?_ (bounds.mono fun _ p => p.1) (bounds.mono fun _ p => p.2)
  · simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul atZero) :
      Tendsto (fun s : ℝ => 2 - 2*s) (𝓝[>] 0) (𝓝 (2 - 2*0)))
  · simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul atZero) :
      Tendsto (fun s : ℝ => 2 + 5*s) (𝓝[>] 0) (𝓝 (2 + 5*0)))

end BinaryReduction.WindowLimit
