import Truncation

/-! From the fixed-path query lower bounds of §8 to the batch exponent.
The order of limits is explicit: the dimension tends to infinity at each
fixed precision, and the final bound holds for every sufficiently small
positive precision. Here q is a nonnegative expected-query upper bound. -/

namespace HiddenPath.RoundBound

/-- The epsilon–N form of the subquadratic budget for nonnegative costs. -/
def Subquadratic (q : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n ≥ n₀, q n ≤ c * (n : ℝ) ^ 2

/-- An eventual quadratic lower bound, with constants allowed to depend on
the fixed path length and requested precision. -/
def AtLeastQuadratic (q : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (n : ℝ) ^ 2 ≤ q n

/-- Both task-specific query theorems give the same numerical bound after
their dimension thresholds (which may differ between estimation and search). -/
theorem quadratic_of_path_bound {k : ℕ} {q : ℕ → ℝ} (hk : 0 < k) (n₀ : ℕ)
    (lower : ∀ n ≥ n₀, (n : ℝ) ^ 2 / (2304 * (k : ℝ)) ≤ q n) :
    AtLeastQuadratic q := by
  refine ⟨1 / (2304 * (k : ℝ)), by positivity, n₀, ?_⟩
  intro n hn
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using lower n hn

theorem incompatible {q : ℕ → ℝ} (hsmall : Subquadratic q)
    (hlarge : AtLeastQuadratic q) : False := by
  obtain ⟨c, hc, n₁, hl⟩ := hlarge
  obtain ⟨n₂, hu⟩ := hsmall (c / 2) (by positivity)
  let n := max n₁ n₂ + 1
  have h₁ : n₁ ≤ n := by dsimp [n]; omega
  have h₂ : n₂ ≤ n := by dsimp [n]; omega
  have hn : 0 < n := by dsimp [n]; omega
  have hgap : (c / 2) * (n : ℝ)^2 < c * (n : ℝ)^2 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  exact (not_lt_of_ge ((hl n h₁).trans (hu n h₂))) hgap

/-- Pointwise form, suitable for either task: if permitting at most `2*k`
batches forces a quadratic number of queries for every eligible path length,
then a subquadratic family needs more than `1/(4*sqrt s)` batches. -/
theorem batches_for_precision (s : ℝ) (q : ℕ → ℝ) (B : ℕ)
    (hs : 0 < s) (hsmall : s ≤ 1 / 64) (hsub : Subquadratic q)
    (hard : ∀ k : ℕ, 1 ≤ k → s < 1 / (4 * (k : ℝ) * (k + 1)) →
      B ≤ 2 * k → AtLeastQuadratic q) :
    1 / (4 * Real.sqrt s) < (B : ℝ) := by
  obtain ⟨k, hk, hlo, _, hgap⟩ := Truncation.path_length_for_precision hs hsmall
  have hb : 2 * k < B := by
    by_contra! h
    exact incompatible hsub (hard k hk hgap h)
  have hb' : 2 * (k : ℝ) < (B : ℝ) := by exact_mod_cast hb
  calc
    1 / (4 * Real.sqrt s) = 2 * (1 / (8 * Real.sqrt s)) := by ring
    _ ≤ 2 * (k : ℝ) := by linarith
    _ < (B : ℝ) := hb'

/-- Family formulation of the Ω(1/√s) conclusion with explicit constants.
There is no common dimension cutoff or common quadratic constant required
across different choices of precision or path length. -/
theorem subquadratic_batch_order (q : ℝ → ℕ → ℝ) (B : ℝ → ℕ)
    (budget : ∀ s, 0 < s → s ≤ 1/64 → Subquadratic (q s))
    (hard : ∀ s, 0 < s → s ≤ 1/64 → ∀ k : ℕ, 1 ≤ k →
      s < 1 / (4 * (k : ℝ) * (k + 1)) → B s ≤ 2 * k → AtLeastQuadratic (q s)) :
    ∀ s, 0 < s → s ≤ 1/64 → 1 / (4 * Real.sqrt s) < (B s : ℝ) :=
  fun s hs hsmall =>
    batches_for_precision s (q s) (B s) hs hsmall (budget s hs hsmall) (hard s hs hsmall)

#print axioms subquadratic_batch_order

end HiddenPath.RoundBound
