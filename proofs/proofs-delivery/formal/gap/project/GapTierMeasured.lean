import GapTierMeasuredCore
import GapRadRadius

namespace Paper01.GapTierMeasured
open Finset GapTierCost GapTierPartition
open scoped Classical
noncomputable section

theorem width {n : ℕ} {a B K : ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    (hk : 0 ≤ K) (hx : 0 < x n) (hy : 0 ≤ y n)
    (S : Fin (lastIndex a (x n/10)+1) → Finset (Fin n))
    (size : ∀ i, (S i).card ≤ draws K (tier a (x n/10) i) n) :
    GapRad.width (block S) (fun i => mass a (x n/10) B (level i)) ≤
      GapTierCost.width n a B K (lastIndex a (x n/10)) :=
  raw_width ha hb hk hx hy S size

theorem scaled {n : ℕ} {c k K : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (hK : 1 ≤ K)
    (hN : 0 < (n:ℝ)) (hx : 1 ≤ x n) (hy : 1 ≤ y n)
    (hlarge : Real.log (4*K) ≤ y n)
    (S : Fin (lastIndex (c*y n) (x n/10)+1) → Finset (Fin n))
    (size : ∀ i, (S i).card ≤ draws K (tier (c*y n) (x n/10) i) n) :
    GapRad.width (block S) (fun i => mass (c*y n) (x n/10)
      (k*Real.sqrt (c*y n)) (level i)) ≤
      (Real.sqrt (6*(c+1)) + 4*k*Real.sqrt 6*Real.sqrt (2+1/c) +
        20*k*Real.sqrt c + 2) * Real.sqrt (y n) := by
  have hy' : 0 < y n := lt_of_lt_of_le zero_lt_one hy
  exact (width (mul_pos hc hy') (mul_nonneg hk (Real.sqrt_nonneg _))
    (zero_le_one.trans hK) (zero_lt_one.trans_le hx) hy'.le S size).trans
    (width_bound hc hk hK hN hx hy hlarge)

#print axioms width
#print axioms scaled
end
end Paper01.GapTierMeasured
