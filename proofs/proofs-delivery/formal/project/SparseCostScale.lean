import StageBudget

/-! Explicit stage-query bounds for the sparse algorithm in §§6–7.
The constants cover ceilings, thresholds, dimension fallbacks, and optional
charging of the one-off baseline-recovery batch to a stage. -/

namespace Paper01.Upper.SparseCostScale

open Paper01.Upper.StageBudget

noncomputable def topCount (d : ℕ) (ε : ℝ) : ℕ := ⌈2 * (d : ℝ) / ε⌉₊
noncomputable def rounds (ε : ℝ) : ℕ := ⌈Real.sqrt (4 / ε)⌉₊
noncomputable def threshold (d : ℕ) (ε : ℝ) : ℝ := ε / (4 * d)
noncomputable def stageQueries (n d : ℕ) (ε : ℝ) : ℝ :=
  n * ((topCount d ε : ℝ) + (rounds ε : ℝ) * (1 + (d : ℝ)) / threshold d ε)

private theorem unit_bounds {d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1) :
    1 ≤ ε⁻¹ ∧ 1 ≤ Real.sqrt ε⁻¹ ∧ 1 ≤ (d : ℝ) * ε⁻¹ := by
  have h : 1 ≤ ε⁻¹ := by simpa only [one_div] using (le_div_iff₀ he).2 (by simpa using he1 : 1*ε ≤ 1)
  have h' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨h, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt h
  · calc
      1 ≤ ε⁻¹ := h
      _ = 1 * ε⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr he.le)

private theorem topCount_le {d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1) :
    (topCount d ε : ℝ) ≤ 3 * d * ε⁻¹ := by
  have h := (Nat.ceil_lt_add_one (show 0 ≤ 2*(d:ℝ)/ε by positivity)).le
  unfold topCount
  rw [div_eq_mul_inv] at h ⊢
  linarith [(unit_bounds hd he he1).2.2]

private theorem rounds_le {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    (rounds ε : ℝ) ≤ 3 * Real.sqrt ε⁻¹ := by
  have hh := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (4/ε))).le
  have heq : Real.sqrt (4/ε) = 2 * Real.sqrt ε⁻¹ := by
    rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [(Real.sqrt_eq_iff_eq_sq (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 2)).2 (by norm_num)]
  unfold rounds
  have := (unit_bounds (d := 1) (by decide) he he1).2.1
  linarith

private theorem power_form {ε : ℝ} (he : 0 < ε) :
    ε⁻¹ ^ (3/2:ℝ) = ε⁻¹ * Real.sqrt ε⁻¹ := by
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (inv_pos.mpr he),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem leading_le {d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1) :
    (d : ℝ) * ε⁻¹ ≤ (d : ℝ)^2 * ε⁻¹ * Real.sqrt ε⁻¹ := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs := (unit_bounds hd he he1).2.1
  calc
    (d : ℝ) * ε⁻¹ = (d : ℝ) * ε⁻¹ * 1 := by ring
    _ ≤ (d : ℝ) * ε⁻¹ * d := mul_le_mul_of_nonneg_left d1 (by positivity)
    _ = (d : ℝ)^2 * ε⁻¹ * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- A normal trial with M top-line reads and at most T consecutive
heavy-column and incident-row reads. -/
theorem stageQueries_le {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1) :
    stageQueries n d ε ≤ 27 * n * (d : ℝ)^2 * ε⁻¹ ^ (3/2:ℝ) := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht : (threshold d ε)⁻¹ = 4*d*ε⁻¹ := by simp [threshold, div_eq_mul_inv]
  have sec : (rounds ε : ℝ) * (1+d) / threshold d ε ≤
      (3 * Real.sqrt ε⁻¹) * (2*d) * (4*d*ε⁻¹) := by
    rw [div_eq_mul_inv, ht]
    gcongr
    · exact rounds_le he he1
    · linarith
  unfold stageQueries
  rw [power_form he]
  calc
    _ ≤ (n : ℝ) * (3*d*ε⁻¹ + (3 * Real.sqrt ε⁻¹) * (2*d) * (4*d*ε⁻¹)) :=
      mul_le_mul_of_nonneg_left (add_le_add (topCount_le hd he he1) sec) (by positivity)
    _ ≤ (n:ℝ) * (27 * ((d:ℝ)^2 * ε⁻¹ * Real.sqrt ε⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [leading_le hd he he1]
    _ = _ := by ring

/-- Reading all entries is within the same stage scale whenever a needed
set of lines or the top M rows does not fit in this dimension. -/
theorem fallback_le {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1)
    (small : n < 4*d+1 ∨ n < topCount d ε) :
    (n : ℝ)^2 ≤ 4 * n * (d : ℝ)^2 * ε⁻¹ ^ (3/2:ℝ) := by
  have ha := (unit_bounds hd he he1).1
  have hn : (n:ℝ) ≤ 4 * d * ε⁻¹ := by
    rcases small with h | h
    · have hh : n ≤ 4*d := by omega
      have h' : (n : ℝ) ≤ 4*d := by exact_mod_cast hh
      have := mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 4*d by positivity)
      linarith
    · have h' : (n:ℝ) ≤ topCount d ε := by exact_mod_cast h.le
      linarith [topCount_le hd he he1, show 0 ≤ (d:ℝ)*ε⁻¹ by positivity]
  rw [power_form he]
  calc
    _ = (n : ℝ) * n := by ring
    _ ≤ (n : ℝ) * (4 * ((d:ℝ)^2 * ε⁻¹ * Real.sqrt ε⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [leading_le hd he he1]
    _ = _ := by ring

theorem baseline_reads_le {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1) :
    (n : ℝ) * (6 * d + 2) ≤ 8 * n * (d : ℝ)^2 * ε⁻¹ ^ (3/2:ℝ) := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ha := (unit_bounds hd he he1).1
  have hda := mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ d by positivity)
  rw [power_form he]
  calc
    _ ≤ (n : ℝ) * (8 * ((d:ℝ)^2 * ε⁻¹ * Real.sqrt ε⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [leading_le hd he he1]
    _ = _ := by ring

noncomputable def costEnvelope (n d : ℕ) (ε : ℝ) : ℝ :=
  n * (6 * (d:ℝ) + 2) +
    (if n < 4*d+1 ∨ n < topCount d ε then (n:ℝ)^2 else stageQueries n d ε)

theorem costEnvelope_le {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1) :
    costEnvelope n d ε ≤ 35 * n * (d : ℝ)^2 * ε⁻¹ ^ (3/2:ℝ) := by
  have h₀ := baseline_reads_le (n := n) hd he he1
  unfold costEnvelope
  split_ifs with h
  · have hf := fallback_le hd he he1 h
    have hnn : 0 ≤ (n:ℝ) * (d:ℝ)^2 * ε⁻¹ ^ (3/2:ℝ) := by positivity
    linarith
  · linarith [stageQueries_le (n := n) hd he he1]

/-- Summing the explicit normal or fallback costs across the actual stopping
schedule gives the asserted O(n d² s^(-3/2)) bound. -/
theorem all_stages {n d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hsmall : s < 1) :
    ∑ j ∈ Finset.range (stages s hs), costEnvelope n d (tolerance j) ≤
      (35 * n * (d:ℝ)^2) * ((8/5:ℝ)^(3/2:ℝ) / ((8/5:ℝ)^(3/2:ℝ)-1)) *
        (8/s)^(3/2:ℝ) := by
  apply total_budget hs hsmall (by norm_num) (by positivity)
  intro j _
  apply costEnvelope_le hd (div_pos (width_pos j) (by norm_num))
  have hw : width j ≤ 1 := pow_le_one₀ (by norm_num : 0 ≤ (5/8:ℝ)) (by norm_num)
  linarith

#print axioms all_stages
end Paper01.Upper.SparseCostScale
