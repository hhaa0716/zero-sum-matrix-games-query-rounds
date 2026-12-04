import Mathlib

/-! Finite-tape accounting for the dyadic stopping rule in Appendix E.
The tape law is arbitrary.  A conditional failure bound is supplied on each
individual reached transcript as an inequality of *unnormalized* masses.
Thus zero-mass histories need no conditional-probability convention. -/

namespace Paper01.FareyDyadic

open Finset

variable {Ω H : Type*} [Fintype H] [DecidableEq H]

/-- The mass of a stage's active tapes. -/
def mass (active : Finset Ω) (p : Ω → ℝ) : ℝ := ∑ ω ∈ active, p ω

/-- The mass restricted to a single observed history. -/
def fiber (active : Finset Ω) (p : Ω → ℝ) (hist : Ω → H) (h : H) : ℝ :=
  ∑ ω ∈ active, if hist ω = h then p ω else 0

theorem fibers_sum (active : Finset Ω) (p : Ω → ℝ) (hist : Ω → H) :
    ∑ h : H, fiber active p hist h = mass active p := by
  classical
  simp only [fiber, mass, Finset.sum_comm (s := (Finset.univ : Finset H)) (t := active)]
  simp

/-- Summing the history-by-history continuation bound gives the unconditional
survival recurrence, including on algorithms with private tape. -/
theorem next_mass (active next : Finset Ω) (p : Ω → ℝ) (hist : Ω → H)
    (hcond : ∀ h, fiber next p hist h ≤ (1 / 6 : ℝ) * fiber active p hist h) :
    mass next p ≤ (1 / 6 : ℝ) * mass active p := by
  rw [← fibers_sum next p hist, ← fibers_sum active p hist, Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => hcond h

/-- A dyadically increasing fee times a survival probability at most `6⁻ʲ`
is at most `3⁻ʲ` times the initial fee. -/
theorem weighted_survival {stages : ℕ} (active : ℕ → Finset Ω) (p : Ω → ℝ)
    (hist : ℕ → Ω → H) (p₀ : mass (active 0) p ≤ 1)
    (cond : ∀ j, j + 1 < stages → ∀ h, fiber (active (j+1)) p (hist j) h ≤
      (1 / 6 : ℝ) * fiber (active j) p (hist j) h)
    {j : ℕ} (hj : j < stages) :
    (2 : ℝ)^j * mass (active j) p ≤ (1 / 3 : ℝ)^j := by
  induction j with
  | zero => simpa using p₀
  | succ j ih =>
    have hnext := next_mass _ _ _ _ (cond j hj)
    have hprev := ih (Nat.lt_of_succ_lt hj)
    calc
      (2 : ℝ)^(j+1) * mass (active (j+1)) p
          ≤ 2^(j+1) * (1/6 * mass (active j) p) :=
            mul_le_mul_of_nonneg_left hnext (by positivity)
      _ = (2^j * mass (active j) p) * (1/3) := by rw [pow_succ]; ring
      _ ≤ (1/3 : ℝ)^j * (1/3) := mul_le_mul_of_nonneg_right hprev (by norm_num)
      _ = (1/3 : ℝ)^(j+1) := (pow_succ _ _).symm

theorem geometric_tail (stages : ℕ) :
    (∑ j ∈ range stages, (1/3 : ℝ)^j) = (3/2) * (1 - (1/3 : ℝ)^stages) := by
  induction stages with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Expected number of batches, counting every executed stage on every tape.
Index zero denotes the first level fine enough to distinguish this input's
true value. Every stage uses at most `B * 2^j` batches on active tapes and
zero otherwise. Only the conditional failure estimate depends on the solver. -/
theorem expected_tail {stages : ℕ} (tapes : Finset Ω) (p : Ω → ℝ)
    (active : ℕ → Finset Ω) (hist : ℕ → Ω → H) (fee : ℕ → Ω → ℝ) (B : ℝ)
    (hp : ∀ ω ∈ tapes, 0 ≤ p ω) (hB : 0 ≤ B)
    (hsub : ∀ j, j < stages → active j ⊆ tapes)
    (p₀ : mass (active 0) p ≤ 1)
    (cond : ∀ j, j + 1 < stages → ∀ h, fiber (active (j+1)) p (hist j) h ≤
      (1 / 6 : ℝ) * fiber (active j) p (hist j) h)
    (hon : ∀ j < stages, ∀ ω ∈ active j, fee j ω ≤ B * (2:ℝ)^j)
    (hoff : ∀ j < stages, ∀ ω ∈ tapes, ω ∉ active j → fee j ω = 0) :
    (∑ ω ∈ tapes, p ω * ∑ j ∈ range stages, fee j ω) ≤ 3/2 * B := by
  classical
  have cost (j : ℕ) (hj : j < stages) :
      (∑ ω ∈ tapes, p ω * fee j ω) ≤ B * (1/3 : ℝ)^j := by
    calc
      _ = ∑ ω ∈ active j, p ω * fee j ω := by
        symm
        apply Finset.sum_subset (hsub j hj)
        intro ω hω hnot
        simp [hoff j hj ω hω hnot]
      _ ≤ ∑ ω ∈ active j, p ω * (B * (2:ℝ)^j) := by
        apply Finset.sum_le_sum
        intro ω hω
        exact mul_le_mul_of_nonneg_left (hon j hj ω hω) (hp ω (hsub j hj hω))
      _ = B * ((2:ℝ)^j * mass (active j) p) := by
        rw [← Finset.sum_mul, mass]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_survival active p hist p₀ cond hj) hB
  calc
    _ = ∑ j ∈ range stages, ∑ ω ∈ tapes, p ω * fee j ω := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ j ∈ range stages, B * (1/3 : ℝ)^j :=
      Finset.sum_le_sum fun j hj => cost j (Finset.mem_range.mp hj)
    _ = B * ((3/2) * (1 - (1/3 : ℝ)^stages)) := by rw [← Finset.mul_sum, geometric_tail]
    _ ≤ 3/2 * B := by
      have hpow : 0 ≤ (1/3 : ℝ)^stages := by positivity
      nlinarith [mul_nonneg hB hpow]

/-- Before the first resolving level, charging for every stage on every tape
costs strictly less than one copy of the first resolving stage's envelope. -/
theorem prefix_bound (k : ℕ) (B : ℝ) (fee : ℕ → ℝ) (hB : 0 ≤ B)
    (hfee : ∀ j < k, fee j ≤ B * (2:ℝ)^j) :
    (∑ j ∈ range k, fee j) ≤ B * (2:ℝ)^k := by
  have geom (t : ℕ) : (∑ j ∈ range t, (2:ℝ)^j) = 2^t - 1 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ j ∈ range k, B * (2:ℝ)^j :=
      Finset.sum_le_sum fun j hj => hfee j (Finset.mem_range.mp hj)
    _ = B * ((2:ℝ)^k-1) := by rw [← Finset.mul_sum, geom]
    _ ≤ _ := by linarith

/-- From dyadic stage envelopes and the transcript-by-transcript continuation
bound, obtain an explicit per-input `10 B qD` bound (here `d = qD`).
`cut` encodes that the preceding level, if any, had inverse width `< 2qD`.
`first` is the index of the first resolving stage, counted from width one. -/
theorem per_input_batches {stages first : ℕ} (tapes : Finset Ω) (p : Ω → ℝ)
    (active : ℕ → Finset Ω) (hist : ℕ → Ω → H) (fee : ℕ → Ω → ℝ) (B d : ℝ)
    (hp : ∀ ω ∈ tapes, 0 ≤ p ω) (hnorm : ∑ ω ∈ tapes, p ω = 1) (hB : 0 ≤ B)
    (hd : 1 ≤ d) (cut : ∀ j, first = j + 1 → (2:ℝ)^j < 2 * d)
    (pre : ∀ ω ∈ tapes, ∀ j < first, fee j ω ≤ B * (2:ℝ)^j)
    (hsub : ∀ j, j < stages → active j ⊆ tapes) (p₀ : mass (active 0) p ≤ 1)
    (cond : ∀ j, j + 1 < stages → ∀ h, fiber (active (j+1)) p (hist j) h ≤
      (1 / 6 : ℝ) * fiber (active j) p (hist j) h)
    (hon : ∀ j < stages, ∀ ω ∈ active j, fee (first+j) ω ≤ B * (2:ℝ)^(first+j))
    (hoff : ∀ j < stages, ∀ ω ∈ tapes, ω ∉ active j → fee (first+j) ω = 0) :
    (∑ ω ∈ tapes, p ω * ∑ j ∈ range (first+stages), fee j ω) ≤ 10 * B * d := by
  classical
  have first_bound : (2:ℝ)^first ≤ 4*d := by
    cases first with
    | zero => norm_num; linarith
    | succ j => have := cut j rfl; rw [pow_succ]; linarith
  have htail := expected_tail tapes p active hist (fun j => fee (first+j)) (B * (2:ℝ)^first)
    hp (by positivity) hsub p₀ cond (by
      intro j hj ω hω
      simpa [pow_add, mul_assoc] using hon j hj ω hω) hoff
  have hpre : (∑ ω ∈ tapes, p ω * ∑ j ∈ range first, fee j ω) ≤ B * (2:ℝ)^first := by
    calc
      _ ≤ ∑ ω ∈ tapes, p ω * (B * (2:ℝ)^first) := Finset.sum_le_sum fun ω hω =>
            mul_le_mul_of_nonneg_left (prefix_bound _ _ _ hB (pre ω hω)) (hp ω hω)
      _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]
  simp only [Finset.sum_range_add, mul_add, Finset.sum_add_distrib]
  nlinarith [mul_le_mul_of_nonneg_left first_bound hB]

end Paper01.FareyDyadic
