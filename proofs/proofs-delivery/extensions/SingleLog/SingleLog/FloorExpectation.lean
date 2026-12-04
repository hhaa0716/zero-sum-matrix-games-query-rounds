import SingleLog.PermutationSampler

/-! Expected-payoff bias of the actual first offered ticket on an independent
uniform ballot. The bound is uniform in the current active set and weights. -/
namespace Paper01.SingleLog.FloorExpectation
open Finset PrivateTape PermutationSampler
open scoped BigOperators
noncomputable section

variable {I : Type*}

/-- Dropping at most a fraction `e` of each label's mass changes the
expectation of every function into [0,1] by at most `e`. -/
theorem truncate_mean (A : Finset I) (u c f : I → ℝ) (e : ℝ)
    (hc : ∀ i ∈ A, 0 ≤ c i) (hcu : ∀ i ∈ A, c i ≤ u i)
    (hloss : ∀ i ∈ A, u i - c i ≤ e * u i)
    (hC : 0 < ∑ i ∈ A, c i)
    (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ 1) :
    |(∑ i ∈ A, c i * f i) / (∑ i ∈ A, c i) -
      (∑ i ∈ A, u i * f i) / (∑ i ∈ A, u i)| ≤ e := by
  let μ := (∑ i ∈ A, c i * f i) / (∑ i ∈ A, c i)
  have hU : 0 < ∑ i ∈ A, u i := hC.trans_le (sum_le_sum hcu)
  have hμ0 : 0 ≤ μ := div_nonneg (sum_nonneg fun i hi =>
    mul_nonneg (hc i hi) (hf i hi).1) hC.le
  have hμ1 : μ ≤ 1 := (div_le_one hC).mpr (sum_le_sum fun i hi =>
    mul_le_of_le_one_right (hc i hi) (hf i hi).2)
  have centered : ∑ i ∈ A, c i * (f i - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    dsimp [μ]
    field_simp
    ring
  have identity :
      (∑ i ∈ A, (u i - c i) * (f i - μ)) =
        (∑ i ∈ A, u i * f i) - (∑ i ∈ A, u i) * μ := by
    simp only [sub_mul, sum_sub_distrib]
    rw [centered, sub_zero]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  have lower : ∀ i ∈ A, -(e * u i) ≤ (u i - c i) * (f i - μ) := by
    intro i hi
    have hbad := mul_le_mul_of_nonneg_left (show -1 ≤ f i - μ by linarith [(hf i hi).1])
      (sub_nonneg.mpr (hcu i hi))
    linarith only [hbad, hloss i hi]
  have upper : ∀ i ∈ A, (u i - c i) * (f i - μ) ≤ e * u i := by
    intro i hi
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (hcu i hi))
      (by linarith [(hf i hi).2] : f i - μ ≤ 1)).trans (hloss i hi)
  have low := sum_le_sum lower
  have high := sum_le_sum upper
  rw [identity, sum_neg_distrib, ← mul_sum] at low
  rw [identity, ← mul_sum] at high
  change |μ - _| ≤ e
  rw [abs_le]
  constructor
  · have h := (div_le_iff₀ hU).mpr
        (by nlinarith only [high] :
          (∑ i ∈ A, u i * f i) ≤ (μ + e) * (∑ i ∈ A, u i))
    linarith
  · have h := (le_div_iff₀ hU).mpr
        (by nlinarith only [low] :
          (μ - e) * (∑ i ∈ A, u i) ≤ (∑ i ∈ A, u i * f i))
    linarith

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- Every active label offers at least one ticket, and its prefix fits the
fixed ambient ticket stock, for the paper's range of reachable weights. -/
theorem ballot_counts {M H : ℕ} (A : Finset I) (w : I → ℝ)
    (hA : A.Nonempty) (hH : 2^M ≤ H)
    (hw : ∀ i ∈ A, 1 / (2:ℝ)^M ≤ w i ∧ w i ≤ (2:ℝ)^M) :
    (∀ i ∈ A, ⌊(H:ℝ) * w i⌋₊ ≤ H * 2^M) ∧
    (∃ i ∈ A, 0 < ⌊(H:ℝ) * w i⌋₊) := by
  constructor
  · intro i hi
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left (hw i hi).2 (Nat.cast_nonneg H)
  · obtain ⟨i, hi⟩ := hA
    refine ⟨i, hi, Nat.floor_pos.mpr ?_⟩
    have powerPos : 0 < (2:ℝ)^M := by positivity
    have a := (div_le_iff₀ powerPos).mp (hw i hi).1
    have w0 : 0 ≤ w i := ((by positivity : 0 ≤ 1/(2:ℝ)^M).trans (hw i hi).1)
    have scale : (2:ℝ)^M ≤ H := by exact_mod_cast hH
    simpa only [mul_comm (w i)] using a.trans (mul_le_mul_of_nonneg_left scale w0)

/-- The actual first-ticket expected payoff differs from exact weighted
selection by at most `2^M/H`, for each fixed conditional payoff vector. -/
theorem floor_pick_payoff {M H b : ℕ} (A : Finset I) (w f : I → ℝ)
    (hH : 0 < H) (hw : ∀ i ∈ A, 1 / (2:ℝ)^M ≤ w i)
    (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ 1)
    (bound : ∀ i ∈ A, ⌊(H:ℝ) * w i⌋₊ ≤ b)
    (positive : ∃ i ∈ A, 0 < ⌊(H:ℝ) * w i⌋₊) :
    |uniform (fun p => f ((floorProfile A H w bound positive).pick p)) -
      (∑ i ∈ A, w i * f i) / (∑ i ∈ A, w i)| ≤ (2:ℝ)^M / H := by
  rw [floor_pick_mean]
  let c (i : I) : ℝ := ⌊(H:ℝ) * w i⌋₊
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have powPos : 0 < (2:ℝ)^M := by positivity
  have hw0 (i) (hi : i ∈ A) : 0 ≤ (H:ℝ) * w i := mul_nonneg hH'.le
    ((by positivity : 0 ≤ 1 / (2:ℝ)^M).trans (hw i hi))
  have c0 (i : I) : 0 ≤ c i := Nat.cast_nonneg _
  obtain ⟨j,hj,hpos⟩ := positive
  have h0 : 0 < ∑ i ∈ A, c i := sum_pos' (fun i _ => c0 i)
    ⟨j, hj, by dsimp only [c]; exact_mod_cast hpos⟩
  have hloss (i) (hi : i ∈ A) :
      (H:ℝ) * w i - c i ≤ ((2:ℝ)^M / H) * ((H:ℝ) * w i) := by
    have left := Nat.lt_floor_add_one ((H:ℝ) * w i)
    have right := (div_le_iff₀ powPos).mp (hw i hi)
    rw [← mul_assoc, div_mul_cancel₀ _ hH'.ne']
    change (H:ℝ) * w i - (⌊(H:ℝ) * w i⌋₊:ℝ) ≤ _
    linarith only [left, right, mul_comm (w i) ((2:ℝ)^M)]
  have approx := truncate_mean A (fun i => (H:ℝ) * w i) c f ((2:ℝ)^M/H)
    (fun i _ => c0 i) (fun i hi => Nat.floor_le (hw0 i hi)) hloss h0 hf
  simpa only [mul_assoc, ← mul_sum, mul_div_mul_left _ _ hH'.ne', c] using approx

#print axioms floor_pick_payoff
end
end Paper01.SingleLog.FloorExpectation
