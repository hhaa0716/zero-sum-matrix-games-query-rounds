import DenseBasicSchedule

/-! The single failure allowance and the three integer sample allocations
for the §4 algorithm. They are precisely the counts charged by the batch
and entry schedules. -/
namespace Paper01.Upper.DenseExplicit

open Finset Filter Paper01.DrawCounts Paper01.Upper.StageBudget
open Paper01.Upper.DenseBasicSchedule Paper01.Upper.DenseBasicCost
noncomputable section

def allowance (s : ℝ) (hs : 0 < s) : ℝ := 1 / (6 * ((batches s hs : ℝ) + 1))

theorem allowance_range (s : ℝ) (hs : 0 < s) :
    0 < allowance s hs ∧ allowance s hs < 1 := by
  have h : (0:ℝ) ≤ batches s hs := Nat.cast_nonneg _
  unfold allowance
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

def rows (n : ℕ) (ξ : ℝ) (j : ℕ) : ℕ := preRows n (delta j) ξ
def columns (n : ℕ) (ξ : ℝ) (j : ℕ) : ℕ :=
  columnDraws n (netSize n (delta j)) ((2:ℝ)^clippingExponent n (1/4)) (delta j) ξ
def empirical (n : ℕ) (ξ : ℝ) (j : ℕ) : ℕ := empiricalDraws n (delta j) ξ

/-- The K, N and k sufficient for the actual per-stage failure theorem,
with the expected k+1 empirical samples including its integer slack. -/
theorem stage_parameters {n : ℕ} (hn : 0 < n) {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) :
    (netSize n (tolerance j / 16):ℝ)*Real.log n - Real.log ξ ≤
        (rows n ξ j:ℝ)*((rows n ξ j:ℝ)/n) ∧
    columns n ξ j = columnDraws n (netSize n (tolerance j / 16))
      ((2:ℝ)^clippingExponent n (1/4)) (tolerance j / 16) ξ ∧
    Real.log (2*(n:ℝ)/ξ) ≤ 2*((empirical n ξ j:ℝ)+1)*(tolerance j / 16)^2 := by
  have hp : 0 < delta j := delta_pos j
  have hw : width j ≤ 1 := pow_le_one₀ (by norm_num : 0 ≤ (5/8:ℝ)) (by norm_num)
  have hd1 : delta j ≤ 1 := by unfold delta tolerance; linarith
  refine ⟨preRows_entropy hn hp hd1 hξ, rfl, ?_⟩
  have he := empirical_budget hn hp hξ
  change Real.log (2*(n:ℝ)/ξ) ≤ 2*((empiricalDraws n (delta j) ξ:ℝ)+1)*(delta j)^2
  linarith [sq_nonneg (delta j)]

/-- With the paper's a=1/4, the stage failure budget is one survey and
three samplers per inner round. This allocation stays below 1/6 in total. -/
theorem total_failure (s : ℝ) (hs : 0 < s) :
    ∑ j ∈ range (stages s hs), (1 + 3*(steps j:ℝ))*allowance s hs ≤ 1/6 := by
  rw [← sum_mul]
  have eq : (∑ j ∈ range (stages s hs), (1 + 3*(steps j:ℝ))) = (batches s hs:ℝ) := by
    simp [batches]
  rw [eq]
  unfold allowance
  have h : (0:ℝ) ≤ batches s hs := Nat.cast_nonneg _
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- These are the same counts in the budget and the probability analysis.
At fixed s the entry coefficient is independent of n, and the batch
coefficient is absolute, also independent of s. -/
theorem costs (s : ℝ) (hs : 0 < s) (h1 : s < 1) :
    (batches s hs : ℝ) ≤
      (28 * (Real.sqrt (8/5) / (Real.sqrt (8/5)-1)) * Real.sqrt 8) / Real.sqrt s ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (queries s hs n (allowance s hs):ℝ) ≤ C*((n:ℝ)^(3/2:ℝ)*Real.log (2*(n:ℝ))) :=
  ⟨batches_le s hs h1, queries_order s hs (allowance s hs)⟩

#print axioms stage_parameters
#print axioms total_failure
#print axioms costs
end
end Paper01.Upper.DenseExplicit
