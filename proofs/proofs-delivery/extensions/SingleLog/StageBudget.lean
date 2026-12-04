import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The stopping rule and budget summation for §§4–7. The trial width is
`(5/8)^j` and the actual tolerance charged to trial `j` is one eighth of
that width. Only trials whose opening width exceeds the target are run. -/

namespace Paper01.Upper.StageBudget

open Finset

noncomputable def width (j : ℕ) : ℝ := (5/8 : ℝ)^j

noncomputable def tolerance (j : ℕ) : ℝ := width j / 8

theorem update_width (L H : ℝ) :
    H - ((L+H)/2 - (H-L)/8) = (5/8)*(H-L) ∧
    (L+H)/2 + (H-L)/8 - L = (5/8)*(H-L) := by
  constructor <;> ring

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

theorem width_succ (j : ℕ) : width (j+1) = width j * (5/8) := by
  simp [width, pow_succ]

private theorem reaches {s : ℝ} (hs : 0 < s) : ∃ j, width j ≤ s := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (5/8:ℝ) < 1)
  exact ⟨j, hj.le⟩

/-- First completed trial count at which the maintained width is at most s. -/
noncomputable def stages (s : ℝ) (hs : 0 < s) : ℕ := Nat.find (reaches hs)

theorem stopped {s : ℝ} (hs : 0 < s) : width (stages s hs) ≤ s :=
  Nat.find_spec (reaches hs)

theorem active {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : j < stages s hs) : s < width j := by
  exact lt_of_not_ge (Nat.find_min (reaches hs) hj)

private theorem tolerance_succ (j : ℕ) :
    (tolerance (j+1))⁻¹ = (tolerance j)⁻¹ * (8/5:ℝ) := by
  unfold tolerance
  rw [width_succ]
  have hw := (width_pos j).ne'
  field_simp

private theorem telescopes (j : ℕ) (p : ℝ) :
    (∑ i ∈ range (j+1), (tolerance i)⁻¹ ^ p) * ((8/5 : ℝ)^p - 1) =
      (tolerance j)⁻¹ ^ p * (8/5 : ℝ)^p - (tolerance 0)⁻¹ ^ p := by
  induction j with
  | zero => simp [mul_sub]
  | succ j ih =>
    rw [sum_range_succ, add_mul, ih, tolerance_succ]
    have h : 0 ≤ (tolerance j)⁻¹ := inv_nonneg.mpr (div_nonneg (width_pos j).le (by norm_num))
    rw [Real.mul_rpow h (by norm_num : (0:ℝ) ≤ 8/5)]
    ring

/-- Deterministic budget envelope for every positive power. At p=1/2 it
gives the batch bound, at p=3/2 the sparse query sum, and at p=7/2 the
dense query sum. Coefficients may depend on the input or requested
precision but are constant across the trials being summed. -/
theorem total_budget {s p C : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hp : 0 < p) (hC : 0 ≤ C) (cost : ℕ → ℝ)
    (each : ∀ j < stages s hs, cost j ≤ C * (tolerance j)⁻¹ ^ p) :
    ∑ j ∈ range (stages s hs), cost j ≤
      C * ((8/5:ℝ)^p / ((8/5:ℝ)^p-1)) * (8 / s)^p := by
  have hstop := stopped hs
  generalize hN : stages s hs = N at hstop ⊢
  cases N with
  | zero =>
    have h1 : (1:ℝ) ≤ s := by simpa [width] using hstop
    exact (hs1.not_ge h1).elim
  | succ t =>
    have ha : s < width t := active hs (by rw [hN]; omega)
    have hw : 0 < width t := width_pos t
    have hlast : (tolerance t)⁻¹ ≤ 8/s := by
      unfold tolerance
      rw [inv_div]
      exact div_le_div_of_nonneg_left (by norm_num) hs ha.le
    have ha' : 0 ≤ (tolerance t)⁻¹ := inv_nonneg.mpr (div_nonneg hw.le (by norm_num))
    have hlast' := Real.rpow_le_rpow ha' hlast hp.le
    let b : ℝ := (8/5:ℝ)^p
    have hb : 1 < b := Real.one_lt_rpow (by norm_num) hp
    have hzero : 0 ≤ (tolerance 0)⁻¹ ^ p := by
      apply Real.rpow_nonneg
      exact inv_nonneg.mpr (div_nonneg (width_pos 0).le (by norm_num))
    have hgeom : ∑ j ∈ range (t+1), (tolerance j)⁻¹ ^ p ≤ b / (b-1) * (8/s)^p := by
      calc
        _ ≤ ((8/s)^p * b) / (b-1) := by
          apply (le_div_iff₀ (show 0 < b-1 by linarith)).2
          calc
            _ = (tolerance t)⁻¹ ^ p * b - (tolerance 0)⁻¹ ^ p := telescopes t p
            _ ≤ (8/s)^p * b := (sub_le_self _ hzero).trans
              (mul_le_mul_of_nonneg_right hlast' (zero_le_one.trans hb.le))
        _ = _ := by ring
    calc
      _ ≤ ∑ j ∈ range (t+1), C * (tolerance j)⁻¹ ^ p :=
        sum_le_sum (fun j hj => each j (by rw [hN]; exact mem_range.mp hj))
      _ = C * ∑ j ∈ range (t+1), (tolerance j)⁻¹ ^ p := (mul_sum _ _ _).symm
      _ ≤ _ := by simpa [b, mul_assoc] using mul_le_mul_of_nonneg_left hgeom hC

#print axioms total_budget

/-- A trial pays a fixed number of setup batches and a fixed number of batches
for each of the ceiling-rounded number of inner steps. -/
noncomputable def trialBatches (setup per : ℕ) (κ : ℝ) (j : ℕ) : ℕ :=
  setup + per * ⌈Real.sqrt (κ / tolerance j)⌉₊

theorem inv_sqrt_one_le (j : ℕ) : 1 ≤ (Real.sqrt (tolerance j))⁻¹ := by
  have hw : width j ≤ 1 := pow_le_one₀ (by norm_num : 0 ≤ (5/8:ℝ)) (by norm_num)
  have h0 : 0 < tolerance j := div_pos (width_pos j) (by norm_num)
  have h1 : tolerance j ≤ 1 := by unfold tolerance; linarith
  have h : Real.sqrt (tolerance j) ≤ 1 := (Real.sqrt_le_sqrt h1).trans_eq (by simp)
  rw [← one_div, le_div_iff₀ (Real.sqrt_pos.2 h0)]
  simpa using h

theorem trialBatches_le (setup per : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (j : ℕ) :
    (trialBatches setup per κ j : ℝ) ≤
      ((setup:ℝ) + per * (Real.sqrt κ + 1)) * (tolerance j)⁻¹ ^ (1/2:ℝ) := by
  let u := (Real.sqrt (tolerance j))⁻¹
  have h1 : 1 ≤ u := inv_sqrt_one_le j
  have hc := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (κ/tolerance j))).le
  have hb : (⌈Real.sqrt (κ/tolerance j)⌉₊:ℝ) ≤ (Real.sqrt κ+1)*u := by
    calc
      _ ≤ Real.sqrt (κ/tolerance j) + 1 := hc
      _ = Real.sqrt κ * u + 1 := by rw [Real.sqrt_div hκ, div_eq_mul_inv]
      _ ≤ _ := by linarith
  have hsetup : (setup:ℝ) ≤ setup*u := by
    simpa using mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ setup by positivity)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
  unfold trialBatches
  push_cast
  change (setup:ℝ) + per * _ ≤ ((setup:ℝ) + per * (Real.sqrt κ + 1)) * u
  nlinarith [mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ per by positivity)]

/-- Explicit O(1/√s) bound for the full predetermined schedule including all
rounding and setup batches (§§4, 5 and 7). -/
theorem rounded_batch_bound (setup per : ℕ) {s κ : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hκ : 0 ≤ κ) :
    (∑ j ∈ range (stages s hs), (trialBatches setup per κ j:ℝ)) ≤
      (((setup:ℝ) + per*(Real.sqrt κ + 1)) *
      (Real.sqrt (8/5) / (Real.sqrt (8/5)-1)) * Real.sqrt 8) / Real.sqrt s := by
  have h := total_budget (p := (1/2:ℝ)) hs hs1 (by norm_num)
    (C := ((setup:ℝ) + per * (Real.sqrt κ + 1))) (by positivity)
    (fun j => (trialBatches setup per κ j:ℝ))
    (fun j _ => trialBatches_le setup per hκ j)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 8) s] at h
  simpa only [div_eq_mul_inv, mul_assoc] using h

#print axioms rounded_batch_bound

end Paper01.Upper.StageBudget
