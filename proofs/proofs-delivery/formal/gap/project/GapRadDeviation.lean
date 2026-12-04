import GapRadGhostProduct
import GapRadConcentration

/-! Uniform empirical deviation for a finite class, estimated by a deterministic
bound on every fixed sample's conditional sign expectation. -/

namespace Paper01.GapRadDeviation
open Finset Paper01.GapRadGhost Paper01.GapRadSign Paper01.GapRadProduct
open scoped Classical

variable {X T : Type*} [Fintype X] [Nonempty X] [Fintype T] [Nonempty T]

/-- Every test uses the same iid sample. The population expectations, failure
weights and within-sample sign means are all taken with their explicit finite laws. -/
theorem finite_tail (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (k : ℕ) (hk : 0 < k) (B : ℝ) (hB : 0 < B)
    (osc : ∀ t x y, g x t - g y t ≤ B) (C : ℝ)
    (bound : ∀ z : Fin k → X, meanMax (List.ofFn (fun j => g (z j))) 0 ≤ C)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ z ∈ univ.filter (fun z : Fin k → X =>
      ∃ t, 2 * C / (k : ℝ) + u < mu p g t - (∑ j, g (z j) t) / (k : ℝ)),
          ∏ j, p (z j)) ≤ Real.exp (-(2 * (k : ℝ) * u ^ 2) / B ^ 2) := by
  let d (z : Fin k → X) (t : T) := mu p g t - (∑ j, g (z j) t) / (k : ℝ)
  let f (z : Fin k → X) := maximum (d z)
  let bad (z : Fin k → X) := ∃ t, 2 * C / (k : ℝ) + u < d z t
  have hm : mean p f ≤ 2 * C / (k : ℝ) := product_normalized_bound p hp h1 g k hk C bound
  have hc : mean p (fun z => if u ≤ f z - mean p f then 1 else 0) ≤
      Real.exp (-(2 * (k : ℝ) * u ^ 2) / B ^ 2) :=
    GapRadConcentration.empirical_max_tail p hp h1 k hk (fun t x => g x t)
      (mu p g) B hB osc u hu
  have hbad (z : Fin k → X) (hz : bad z) : u ≤ f z - mean p f := by
    obtain ⟨t, ht⟩ := hz
    have hd : d z t ≤ f z := le_maximum _ _
    linarith
  change (∑ z ∈ univ.filter bad, ∏ j, p (z j)) ≤ _
  apply le_trans _ hc
  unfold mean
  rw [sum_filter]
  apply sum_le_sum
  intro z _
  change (if bad z then ∏ j, p (z j) else 0) ≤
    (∏ j, p (z j)) * (if u ≤ f z - mean p f then 1 else 0)
  by_cases hz : bad z
  · rw [if_pos hz, if_pos (hbad z hz), mul_one]
  · simp only [if_neg hz]
    apply mul_nonneg (prod_nonneg fun j _ => hp (z j))
    split_ifs <;> norm_num

#print axioms finite_tail
end Paper01.GapRadDeviation
