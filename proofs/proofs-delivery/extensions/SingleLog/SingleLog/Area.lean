import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Appendix A.6.1: from the two violation moments to the expected area,
support-scan cost and the success probability after pathwise truncation.
The tape law may be nonuniform. No independence of final row and column
sets is required. -/
namespace Paper01.SingleLog.Area
open Finset
open scoped BigOperators

noncomputable section
variable {Ω : Type*} [Fintype Ω]

def mean (p f : Ω → ℝ) : ℝ := ∑ w, p w * f w

theorem initial_sample_square {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ((⌈Real.sqrt ((n:ℝ)*d)⌉₊ : ℕ) : ℝ)^2 ≤ 4*n*d := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hnd : (1:ℝ) ≤ n*d := one_le_mul_of_one_le_of_one_le hn' hd'
  have hr := Real.sqrt_nonneg ((n:ℝ)*d)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n*d by positivity)
  have hlow : 1 ≤ Real.sqrt ((n:ℝ)*d) := by nlinarith
  have hc := Nat.ceil_lt_add_one hr
  have hm : (⌈Real.sqrt ((n:ℝ)*d)⌉₊:ℝ) ≤ 2*Real.sqrt ((n:ℝ)*d) := by linarith
  have hh := mul_self_le_mul_self (show (0:ℝ) ≤ (⌈Real.sqrt ((n:ℝ)*d)⌉₊:ℝ) by positivity) hm
  nlinarith only [hh, hs]

/-- The exact ordered-pair leave-out denominator gives the unnormalized
second moment used in the area estimate. -/
theorem violation_moment_bound {v n d : ℝ} (hn : 0 < n) (hd : 0 < d)
    (m : ℕ) (hm : Real.sqrt (n*d) ≤ m)
    (hpair : v*((m:ℝ)+1)*(m+2) ≤ 2*d^2*n^2) : v ≤ 2*n*d := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n*d by positivity)
  have hmSq := mul_self_le_mul_self (Real.sqrt_nonneg (n*d)) hm
  have hbase : n*d ≤ ((m:ℝ)+1)*(m+2) := by
    nlinarith only [hs, hmSq, (show (0:ℝ) ≤ m by positivity)]
  apply (mul_le_mul_iff_of_pos_right (show (0:ℝ) < ((m:ℝ)+1)*(m+2) by positivity)).mp
  have key := mul_le_mul_of_nonneg_left hbase (show (0:ℝ) ≤ 2*n*d by positivity)
  nlinarith only [hpair, key]

private theorem mean_mono {p f g : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (h : ∀ w, f w ≤ g w) : mean p f ≤ mean p g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (hp w)

private theorem mean_add (p f g : Ω → ℝ) :
    mean p (fun w => f w + g w) = mean p f + mean p g := by
  simp [mean, mul_add, sum_add_distrib]

private theorem mean_const {p : Ω → ℝ} (h : ∑ w, p w = 1) (c : ℝ) :
    mean p (fun _ => c) = c := by simp [mean, ← sum_mul, h]

private theorem mean_scale (p f : Ω → ℝ) (c : ℝ) :
    mean p (fun w => c * f w) = c * mean p f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun w _ => by ring

/-- Sizes are nonnegative. The upper estimate uses only the two marginal
second moments and the deterministic bound on the starting sample size. -/
theorem expected_last_area {p a b : Ω → ℝ} {m n d : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hprob : ∑ w, p w = 1)
    (ha : mean p (fun w => (a w)^2) ≤ 2*n*d)
    (hb : mean p (fun w => (b w)^2) ≤ 2*n*d)
    (hm : m^2 ≤ 4*n*d) :
    mean p (fun w => (m + a w) * (m + b w)) ≤ 12*n*d := by
  have pt (w : Ω) : (m+a w)*(m+b w) ≤ 2*m^2 + (a w)^2 + (b w)^2 := by
    nlinarith only [sq_nonneg (a w - b w), sq_nonneg (m - a w), sq_nonneg (m - b w)]
  have hh := mean_mono hp pt
  rw [mean_add, mean_add, mean_const hprob] at hh
  linarith

/-- The uncorrected trajectory pays once for the final rectangle and the
support scans. The second trajectory costs at most the extra table area
on the tapes on which correction is ever used. -/
theorem expected_corrected_cost {p area extra paid : Ω → ℝ} {n d : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hprob : ∑ w, p w = 1)
    (harea : mean p area ≤ 12*n*d) (hrare : mean p extra ≤ n*d)
    (hpaid : ∀ w, paid w ≤ area w + 2*n*d + extra w) :
    mean p paid ≤ 15*n*d := by
  have hh := mean_mono hp hpaid
  rw [mean_add, mean_add, mean_const hprob] at hh
  linarith

/-- Constant-probability Markov truncation. Equality is allowed at the cap. -/
theorem mass_within_budget {p cost : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ w, 0 ≤ p w) (hprob : ∑ w, p w = 1)
    (hcost : ∀ w, 0 ≤ cost w) (hmean : mean p cost ≤ c) :
    (2:ℝ)/3 ≤ mean p (fun w => if cost w ≤ 3*c then 1 else 0) := by
  classical
  let bad : Ω → ℝ := fun w => if cost w ≤ 3*c then 0 else 1
  let good : Ω → ℝ := fun w => if cost w ≤ 3*c then 1 else 0
  have hconst : (fun w => good w + bad w) = fun _ : Ω => (1:ℝ) := by
    funext w
    dsimp [good,bad]
    split <;> norm_num
  have htotal : mean p good + mean p bad = 1 := by
    rw [← mean_add, hconst, mean_const hprob]
  have hdom (w : Ω) : 3*c*bad w ≤ cost w := by
    by_cases h : cost w ≤ 3*c
    · simpa [bad,h] using hcost w
    · simpa [bad,h] using le_of_not_ge h
  have hh := mean_mono hp hdom
  rw [mean_scale] at hh
  change _ ≤ mean p good
  have hbad : mean p bad ≤ 1/3 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    apply (mul_le_mul_iff_of_pos_right hc).mp
    nlinarith only [hh, hmean]
  linarith

/-- A pathwise comparison paying at most a full table on the rare tapes.
No independence between failure, the selected rectangles, and their cost is used. -/
theorem joint_accounting {p a b cost : Ω → ℝ} (correction : Ω → Prop)
    [DecidablePred correction] {m n d : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hp : ∀ w, 0 ≤ p w) (hprob : ∑ w, p w = 1) (hcost : ∀ w, 0 ≤ cost w)
    (ha : mean p (fun w => (a w)^2) ≤ 2*n*d)
    (hb : mean p (fun w => (b w)^2) ≤ 2*n*d)
    (hm : m^2 ≤ 4*n*d)
    (hrare : mean p (fun w => if correction w then 1 else 0) ≤ 1/(8*(2*n)^3))
    (hpaid : ∀ w, cost w ≤ (m+a w)*(m+b w) + 2*n*d +
      n^2*(if correction w then 1 else 0)) :
    mean p cost ≤ 15*n*d ∧
    (2:ℝ)/3 ≤ mean p (fun w => if cost w ≤ 45*n*d then 1 else 0) := by
  have hnpos : 0 < n := by linarith
  have he := expected_last_area hp hprob ha hb hm
  have hmass : n^2 * (1/(8*(2*n)^3)) ≤ n*d := by
    have hre : n^2 * (1/(8*(2*n)^3)) = 1/(64*n) := by field_simp; ring
    rw [hre, div_le_iff₀ (by positivity)]
    have hnd := one_le_mul_of_one_le_of_one_le hn hd
    have hbig := mul_le_mul_of_nonneg_right hnd (show (0:ℝ) ≤ 64*n by positivity)
    nlinarith only [hbig, hn]
  have hrare' : mean p (fun w => n^2 * (if correction w then 1 else 0)) ≤ n*d := by
    rw [mean_scale]
    exact (mul_le_mul_of_nonneg_left hrare (sq_nonneg n)).trans hmass
  have H := expected_corrected_cost hp hprob he hrare' hpaid
  refine ⟨H, ?_⟩
  have := mass_within_budget (show 0 < 15*n*d by positivity) hp hprob hcost H
  convert this using 1
  ring_nf

#print axioms joint_accounting

end
end Paper01.SingleLog.Area
