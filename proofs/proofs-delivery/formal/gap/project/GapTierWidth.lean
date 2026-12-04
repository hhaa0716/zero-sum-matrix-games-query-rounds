import GapTierLevels
import GapTierLog
import GapTierSum

namespace Paper01.GapTierCost
open Finset
noncomputable section

def width (n : ℕ) (a B K : ℝ) (H : ℕ) :=
  Real.sqrt (Real.log (2*(draws K a n:ℝ))) +
  (∑ i ∈ range H, B/(a*2^i)*Real.sqrt (Real.log (2*(draws K (tier a (x n/10) (i+1)) n:ℝ)))) +
  B/(x n/10)*Real.sqrt (Real.log (2*(n:ℝ))) + Real.sqrt (Real.log 2)

/-- Independent of dimension and of `K` once `log(4K) ≤ log log n`.
The geometric sum proof uses the true shell index, rather than bounding
every shell by the same worst-case width. -/
theorem width_bound {n : ℕ} {c k K : ℝ} (hc : 0<c) (hk : 0≤k) (hK : 1≤K)
    (hN : 0<(n:ℝ)) (hx : 1≤x n) (hy : 1≤y n) (hlarge : Real.log (4*K) ≤ y n) :
    width n (c*y n) (k*Real.sqrt (c*y n)) K (lastIndex (c*y n) (x n/10)) ≤
      (Real.sqrt (6*(c+1)) + 4*k*Real.sqrt 6*Real.sqrt (2+1/c) + 20*k*Real.sqrt c + 2) * Real.sqrt (y n) := by
  let a := c*y n
  let B := k*Real.sqrt a
  let H := lastIndex a (x n/10)
  let t (i : ℕ) := tier a (x n/10) (i+1)
  have hx' : 0<x n := by linarith
  have hy' : 0<y n := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0≤B := by dsimp [B]; positivity
  have ht (i : ℕ) : 0≤t i := by dsimp [t,tier]; exact le_min (by positivity) (by positivity)
  have hT (i : ℕ) (_ : i<H) : t i ≤ a*2^(i+1) := min_le_left _ _
  have hs1 : 1≤Real.sqrt (y n) := Real.one_le_sqrt.mpr hy
  have head : Real.sqrt (Real.log (2*(draws K a n:ℝ))) ≤ Real.sqrt (6*(c+1))*Real.sqrt (y n) := by
    calc
      _ ≤ Real.sqrt (6*(a+y n)) := Real.sqrt_le_sqrt (log_pool ha.le hK hx hy hlarge)
      _ = _ := by dsimp [a]; rw [←Real.sqrt_mul (by positivity)]; congr 1; ring
  have known := Paper01.GapTierSum.shell_sum ha hy'.le hb H t hT
  have middle : (∑ i ∈ range H, B/(a*2^i)*Real.sqrt (Real.log (2*(draws K (t i) n:ℝ)))) ≤
      (4*k*Real.sqrt 6*Real.sqrt (2+1/c))*Real.sqrt (y n) := by
    calc
      _ ≤ ∑ i ∈ range H, Real.sqrt 6*(B/(a*2^i)*Real.sqrt (t i+y n)) := by
        apply sum_le_sum; intro i _
        calc
          _ ≤ B/(a*2^i)*Real.sqrt (6*(t i+y n)) := by gcongr; exact log_pool (ht i) hK hx hy hlarge
          _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤6)]; ring
      _ = Real.sqrt 6 * _ := (mul_sum ..).symm
      _ ≤ Real.sqrt 6 * (4*(B/a)*Real.sqrt (2*a+y n)) := by gcongr
      _ = 4*k*Real.sqrt 6*Real.sqrt (2+1/c) := by
        dsimp [a,B]; rw [Paper01.GapTierSum.scale_constant hc hy']; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs1
  have twolog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have htail : Real.sqrt (Real.log (2*(n:ℝ))) ≤ 2*x n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [Real.log_mul (by norm_num) hN.ne']
    change Real.log 2 + x n ≤ _
    nlinarith [sq_nonneg (x n-1)]
  have tail : B/(x n/10)*Real.sqrt (Real.log (2*(n:ℝ))) ≤ (20*k*Real.sqrt c)*Real.sqrt (y n) := by
    calc
      _ ≤ B/(x n/10)*(2*x n) := by gcongr
      _ = _ := by dsimp [B,a]; rw [Real.sqrt_mul hc.le]; field_simp; ring
  have last : Real.sqrt (Real.log 2) ≤ 2*Real.sqrt (y n) := by
    have hs := Real.sqrt_le_sqrt twolog
    rw [Real.sqrt_one] at hs; linarith
  unfold width; change _ + (∑ i ∈ range H, B/(a*2^i)*Real.sqrt (Real.log (2*(draws K (t i) n:ℝ)))) + _ + _ ≤ _
  linarith only [head, middle, tail, last]

#print axioms width_bound
end
end Paper01.GapTierCost
