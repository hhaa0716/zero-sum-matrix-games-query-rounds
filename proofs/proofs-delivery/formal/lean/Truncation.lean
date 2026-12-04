import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The expectation-to-budget step of §8, for arbitrary probability spaces of
random tapes. A complete run with cost at most the cutoff is retained in full.
-/

open MeasureTheory

namespace HiddenPath.Truncation

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- A run that exceeds the integer cap costs at least one more than the cap.
This version also covers expected cost zero. -/
theorem probability_over_cap (cost : Ω → ℕ) (budget : ℕ) (q : ℝ)
    (hint : Integrable (fun ω => (cost ω : ℝ)) μ)
    (hmean : (∫ ω, (cost ω : ℝ) ∂μ) ≤ q) (hcap : 12 * q ≤ budget) :
    μ.real {ω | budget < cost ω} ≤ 1 / 12 := by
  have heq : {ω | (budget : ℝ) + 1 ≤ (cost ω : ℝ)} = {ω | budget < cost ω} := by
    ext ω
    change (↑budget + 1 ≤ (cost ω : ℝ)) ↔ budget < cost ω
    exact_mod_cast (Nat.succ_le_iff : budget.succ ≤ cost ω ↔ budget < cost ω)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => (cost ω : ℝ))
    (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (cost ω))
    hint ((budget : ℝ) + 1)
  rw [heq] at hmark
  by_contra! hlarge
  have hpos : 0 < (budget : ℝ) + 1 := by positivity
  have hprod := mul_pos hpos (sub_pos.mpr hlarge)
  nlinarith

/-- Choose an integer path length for every sufficiently small real error.
The lower and upper estimates on k make the square-root order explicit. -/
theorem path_length_for_precision {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 64) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 / (8 * Real.sqrt s) ≤ k ∧
      (k : ℝ) ≤ 1 / (4 * Real.sqrt s) ∧ s < 1 / (4 * (k : ℝ) * (k + 1)) := by
  let t := Real.sqrt s
  let u := 1 / (4 * t)
  have ht : 0 < t := Real.sqrt_pos.2 hs
  have htsq : t ^ 2 = s := Real.sq_sqrt hs.le
  have htbound : t ≤ 1 / 8 := by nlinarith
  have hid : 4 * t * u = 1 := by dsimp [u]; field_simp
  have hu : 2 ≤ u := by
    change 2 ≤ 1 / (4 * t)
    apply (le_div_iff₀ (by positivity : 0 < 4 * t)).mpr
    linarith
  let k := ⌊u⌋₊
  have hku : (k : ℝ) ≤ u := Nat.floor_le (by linarith)
  have huk : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
  have hk : 1 ≤ k := (Nat.one_le_floor_iff u).2 (by linarith)
  refine ⟨k, hk, ?_, hku, ?_⟩
  · change 1 / (8 * t) ≤ k
    have heq : 1 / (8 * t) = u / 2 := by dsimp [u]; ring
    rw [heq]
    linarith
  · have htk : t * k ≤ 1 / 4 := by
      have h := mul_le_mul_of_nonneg_left hku ht.le
      nlinarith
    have htk1 : t * ((k : ℝ) + 1) ≤ 1 / 2 := by nlinarith
    have hprod := mul_le_mul htk htk1 (by positivity) (by norm_num : (0:ℝ) ≤ 1/4)
    have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    apply (lt_div_iff₀ (by positivity : 0 < 4 * (k : ℝ) * (k + 1))).mpr
    calc s * (4 * (k : ℝ) * (k + 1)) =
        4 * (t * (k : ℝ)) * (t * ((k : ℝ) + 1)) := by rw [← htsq]; ring
      _ < 1 := by linarith

variable [IsProbabilityMeasure μ]

/-- In particular, success at probability 2/3 remains at least 7/12 on
unmodified successful runs after a cutoff of ceil(12q). -/
theorem retained_success (cost : Ω → ℕ) (q : ℝ) (success : Set Ω)
    (hint : Integrable (fun ω => (cost ω : ℝ)) μ)
    (hmean : (∫ ω, (cost ω : ℝ) ∂μ) ≤ q) (hs : 2 / 3 ≤ μ.real success) :
    7 / 12 ≤ μ.real (success ∩ {ω | cost ω ≤ ⌈12 * q⌉₊}) := by
  let budget := ⌈12 * q⌉₊
  change 7 / 12 ≤ μ.real (success ∩ {ω | cost ω ≤ budget})
  have ho := probability_over_cap μ cost budget q hint hmean (Nat.le_ceil _)
  have hsub : success ⊆ (success ∩ {ω | cost ω ≤ budget}) ∪ {ω | budget < cost ω} := by
    intro ω hω
    by_cases ht : cost ω ≤ budget
    · exact Or.inl ⟨hω, ht⟩
    · exact Or.inr (lt_of_not_ge ht)
  have hu := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith

/-- Converts the paper's bounded-budget success comparison into an explicit
quadratic lower bound. The hypotheses on n hold eventually for every fixed k. -/
theorem quadratic_lower_bound (n k q : ℝ) (hk : 0 < k) (hq : 0 ≤ q)
    (hn : 4 * k + 2 ≤ n) (hscale : 192 * k ≤ n ^ 2)
    (hcompare : (7 / 12 : ℝ) ≤
      1 / 2 + 2 * k * ⌈12 * q⌉₊ / (n - 2 * k - 1) ^ 2) :
    n ^ 2 / (2304 * k) ≤ q := by
  have hden : 0 < (n - 2 * k - 1) ^ 2 := by
    have : 0 < n - 2 * k - 1 := by linarith
    positivity
  have hcollision : (1 / 12 : ℝ) ≤
      2 * k * ⌈12 * q⌉₊ / (n - 2 * k - 1) ^ 2 := by linarith
  have hc := (le_div_iff₀ hden).mp hcollision
  have hb := Nat.ceil_lt_add_one (show 0 ≤ 12 * q by positivity)
  have hb' := mul_lt_mul_of_pos_left hb hk
  have hfac := mul_nonneg
    (show 0 ≤ n - 2 * k - 1 - n / 2 by linarith)
    (show 0 ≤ n - 2 * k - 1 + n / 2 by linarith)
  apply (div_le_iff₀ (show 0 < 2304 * k by positivity)).mpr
  nlinarith

#print axioms probability_over_cap
#print axioms retained_success
#print axioms quadratic_lower_bound
#print axioms path_length_for_precision

end HiddenPath.Truncation
