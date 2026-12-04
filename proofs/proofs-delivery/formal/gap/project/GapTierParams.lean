import GapTierLevels
import GapTierPilotScale

/-! Public numerical parameters of the inverse-log multiscale schedule. -/
namespace Paper01.GapTierParams
open GapTierCost
noncomputable section

def c (eps : ℝ) := eps/8
def a (eps : ℝ) (n : ℕ) := c eps * y n
def B (eps : ℝ) (n : ℕ) := Real.sqrt (a eps n)/32
def H (eps : ℝ) (n : ℕ) := lastIndex (a eps n) (x n/10)
def D (eps : ℝ) (n : ℕ) := H eps n + 1
def scale (eps : ℝ) (n i : ℕ) := tier (a eps n) (x n/10) i
def ds (eps K : ℝ) (n i : ℕ) := draws K (scale eps n i) n
def extra (eps K : ℝ) (n : ℕ) := ∑ i : Fin (H eps n), ds eps K n (i.val+1)
def b (eps : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => B eps n / scale eps n i
def weight (eps : ℝ) (n : ℕ) := 256*x n*B eps n
def alpha (n : ℕ) := Real.exp (-6*y n)
def error (n : ℕ) := 1/x n/4
def delta (n : ℕ) := 1/(64*x n)
def perTier (eps : ℝ) (n : ℕ) := 1/(64*x n*(D eps n:ℝ))
def widthC (eps : ℝ) := Real.sqrt (6*(c eps+1)) + 4*(1/32:ℝ)*Real.sqrt 6*Real.sqrt (2+1/c eps) + 20*(1/32:ℝ)*Real.sqrt (c eps) + 2
def coeff (eps : ℝ) := 2*(2*widthC eps+3)

/-- All scalars here are fixed in terms of n, the requested exponent slack,
and one public constant. Fields contain only numerical facts. -/
structure Numbers (eps K : ℝ) (n : ℕ) : Prop where
  eps_pos : 0<eps
  K_large : 6150≤K
  n_pos : 0<n
  x_one : 1≤x n
  y_one : 1≤y n
  y_logK : Real.log (4*K) ≤ y n
  min_scale : 2 ≤ a eps n
  actual_scale : a eps n < x n/10
  B_one : 1≤B eps n
  D_pos : 0<D eps n
  duration_pos : 0<steps K n
  line_pos : 0<cut K n
  sizes_pos : ∀ i, 0<ds eps K n i
  base_count : ds eps K n 0 = small eps K n
  extra_bound : extra eps K n ≤ layers K n * large K n
  duration_cost : 8*x n ≤ B eps n*(steps K n:ℝ)
  margin : 2*delta n + 4*b eps n 1*b eps n (D eps n) ≤ error n
  total_repr : (D eps n:ℝ)*perTier eps n ≤ delta n
  cover : ∀ i (W : ℝ), W ≤ widthC eps * Real.sqrt (y n) →
    Real.exp (scale eps n i) * (Real.sqrt (2/(ds eps K n i:ℝ)) *
      (2*W + Real.sqrt (6*y n))) ≤ perTier eps n
  noise : 2*x n + 2*(steps K n:ℝ)*(weight eps n^2/(8*(cut K n:ℝ)) + Real.log 2) +
      2*Real.log (1/alpha n) ≤ weight eps n*((steps K n:ℝ)*error n/4)
  total_failure : (steps K n:ℝ)*(2*(D eps n:ℝ)*alpha n) + 2*alpha n ≤
      1/(12*((GapTierPilotScale.mesh n:ℝ)+1))

end
end Paper01.GapTierParams
