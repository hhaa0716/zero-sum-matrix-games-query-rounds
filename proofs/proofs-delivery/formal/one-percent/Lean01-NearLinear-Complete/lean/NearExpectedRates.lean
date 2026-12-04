import NearBoards
import NearAsymptotics

/-! Choose Section 10's dimension threshold independently of the solver,
private tape, and batch count. The penultimate layer must be large for
search. In the value task imposing the same harmless threshold allows the
three lower bounds to use a single dimension condition. -/
namespace Paper01.NearExpectedRates
open Filter NearAsymptotics

noncomputable def collision (n r : ℕ) : ℝ :=
  (2*r/((n:ℝ)-r)) * (n:ℝ)^(-(1/(r:ℝ)))

structure Dimension (n r : ℕ) (c : ℝ) : Prop where
  thresholds : NearBoards.Thresholds n r (size n r)
  large : 96*r ≤ n
  fit : r < n
  nonnegative : 0 ≤ collision n r
  ratios : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ)*(size n r (a+1):ℝ)/(size n r a:ℝ) ≤ collision n r
  tail : 1/(c*(size n r (r-1):ℝ)) ≤ 1/2

theorem eventually_dimension {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, Dimension n r c := by
  apply Filter.eventually_atTop.1
  filter_upwards [eventual_sizes hr, search_tail hr hc, eventually_ge_atTop (96*r)]
    with n hs ht hn
  have fit : r<n := by omega
  have rfac : 0 ≤ (r:ℝ)/((n:ℝ)-r) := by
    apply div_nonneg (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (by exact_mod_cast fit.le)
  refine ⟨⟨hr,fit.le,hs.1,hs.2.1,fun a ha => (hs.2.2.2 a ha).1⟩,
    hn,fit,?_,?_,ht⟩
  · unfold collision
    apply mul_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast fit.le))
  · intro a ha
    rw [Nat.cast_sub fit.le, mul_div_assoc]
    calc
      _ ≤ ((r:ℝ)/((n:ℝ)-r)) * (2*(n:ℝ)^(-(1/(r:ℝ)))) :=
        mul_le_mul_of_nonneg_left (hs.2.2.2 a ha).2 rfac
      _ = _ := by unfold collision; ring

theorem conclude {n r : ℕ} {c q : ℝ} (dim : Dimension n r c) (hq : 0 ≤ q)
    (success : (7/12:ℝ) ≤ 1/2 + (⌈12*q⌉₊:ℝ)*collision n r) :
    (1/(1152*(r:ℝ)))*(n:ℝ)^(1+1/(r:ℝ)) ≤ q := by
  have he : (n:ℝ)^(1+1/(r:ℝ))/(1152*r) ≤ q := by
    apply from_capped_budget dim.thresholds.positive dim.large q hq
    simpa only [collision, mul_assoc] using success
  calc
    _ = (n:ℝ)^(1+1/(r:ℝ))/(1152*r) := by ring
    _ ≤ q := he

#print axioms eventually_dimension
#print axioms conclude
end Paper01.NearExpectedRates
