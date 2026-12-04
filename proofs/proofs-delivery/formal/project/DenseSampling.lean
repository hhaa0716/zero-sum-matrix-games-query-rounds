import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

/-! Section 2. Deterministic consequences of hitting finite families of heavy
threshold sets. Both statements are simultaneous in the post-sampling choice
of the proposed distribution. -/
namespace Paper01.DenseSampling
open Finset
open scoped BigOperators Pointwise

variable {I J T K : Type*}
def dot [Fintype I] (z v : I → ℝ) : ℝ := ∑ i, z i * v i

/-- The finite test-hitting event suffices for *every* feasible candidate,
even when a candidate is selected after observing the entire sample. -/
theorem row_hitting_transfer [Fintype I] [DecidableEq I]
    (group : Finset I) (sample : K → I) (test : T → I → ℝ)
    (v δ η : ℝ) (hδ : 0 ≤ δ)
    (hit : ∀ t, η * group.card < ((group.filter (fun i => v + 2*δ < test t i)).card : ℝ) →
      ∃ a, v + 2*δ < test t (sample a))
    (f : I → ℝ) (net : ∃ t, ∀ i, |f i - test t i| ≤ δ/2)
    (feasible : ∀ a, f (sample a) ≤ v + δ) :
    ((group.filter (fun i => v + 3*δ < f i)).card : ℝ) ≤ η * group.card := by
  obtain ⟨t, ht⟩ := net
  have inc : group.filter (fun i => v + 3*δ < f i) ⊆ group.filter (fun i => v + 2*δ < test t i) := by
    intro i hi
    obtain ⟨h, h'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h, by linarith [(abs_le.mp (ht i)).2]⟩
  by_contra! bad
  obtain ⟨a, ha⟩ := hit t (bad.trans_le (by exact_mod_cast card_le_card inc))
  linarith [(abs_le.mp (ht (sample a))).1, feasible a]

/-- The support-function bound for the empirical columns. The test family
approximates all normalized dual directions; the empirical columns only need
to hit the heavy upper-level sets of those tests at actual column levels. -/
theorem column_hitting_transfer [Fintype J] [Fintype K] [Nonempty K]
    (p u : J → ℝ) (D δ : ℝ) (hD : 0 < D) (hδ : 0 ≤ δ)
    (nonneg : ∀ j, 0 ≤ u j) (dom : ∀ j, u j ≤ D * p j) (total : ∑ j, u j ≤ 1)
    (sample : K → J) (test : T → J → ℝ)
    (hit : ∀ t j, δ/(4*D) ≤ ∑ c ∈ univ.filter (fun c => test t j < test t c), p c →
       ∃ a, test t j < test t (sample a))
    (f : J → ℝ) (bounded : ∀ j, |f j| ≤ 1)
    (net : ∃ t, ∀ j, |f j - test t j| ≤ δ/8) :
    ∃ a, ∑ j, u j * f j ≤ (∑ j, u j) * f (sample a) + δ := by
  classical
  obtain ⟨t, ht⟩ := net
  obtain ⟨a, _, hmax⟩ := exists_max_image univ (fun a => test t (sample a)) univ_nonempty
  let S := univ.filter (fun j => test t (sample a) < test t j)
  have light : ∑ j ∈ S, p j < δ/(4*D) := by
    by_contra! h
    obtain ⟨b, hb⟩ := hit t (sample a) h
    exact (not_lt_of_ge (hmax b (mem_univ _))) hb
  have du : ∑ j ∈ S, u j ≤ δ/4 := by
    calc
      _ ≤ ∑ j ∈ S, D * p j := sum_le_sum fun j _ => dom j
      _ = D * ∑ j ∈ S, p j := (mul_sum ..).symm
      _ ≤ D * (δ / (4*D)) := mul_le_mul_of_nonneg_left light.le hD.le
      _ = _ := by field_simp
  have pointwise (j : J) : u j * f j ≤
      u j * (f (sample a) + δ/4) + (if j ∈ S then 2 * u j else 0) := by
    by_cases h : j ∈ S
    · simp only [if_pos h]
      have hh : f j ≤ f (sample a) + δ/4 + 2 := by
        linarith [(abs_le.mp (bounded j)).2, (abs_le.mp (bounded (sample a))).1]
      nlinarith [mul_le_mul_of_nonneg_left hh (nonneg j)]
    · simp only [if_neg h, add_zero]
      have hc : test t j ≤ test t (sample a) := by simpa [S, not_lt] using h
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (ht j)).2,
        (abs_le.mp (ht (sample a))).1]) (nonneg j)
  refine ⟨a, ?_⟩
  calc
    _ ≤ ∑ j, (u j * (f (sample a) + δ/4) + (if j ∈ S then 2 * u j else 0)) :=
      sum_le_sum fun j _ => pointwise j
    _ = (∑ j, u j) * (f (sample a) + δ/4) + 2 * ∑ j ∈ S, u j := by
      rw [sum_add_distrib, ← sum_mul, ← sum_filter]
      simp [mul_sum]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right total (show 0 ≤ δ/4 by positivity)]

end Paper01.DenseSampling
