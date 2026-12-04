import GapEndPhaseRun
import GapEndPotential

/-! The accepted/rejected phase kernel preserves the product-potential
bound, also when the accepted-history or phase horizon stops the run.
Both uniform draws used by an accepted step have the joint law certified
in `GapEndProposal.mean_split`. -/
namespace Paper01.GapEndPhasePotential
noncomputable section
open Finset GapEnd GapEndProposal GapEndPhaseRun

variable {n : ℕ} [NeZero n]

theorem slot_phi (A : Board n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (anchor hp : Hist n) :
    (∑ o, mass A t anchor hp o * phi A t (advance hp o ++ anchor))
      ≤ phi A t (hp ++ anchor) := by
  calc
    _ = ∑ o, mass A t anchor hp o *
        (match o with | none => phi A t (hp ++ anchor)
                      | some ij => phi A t (ij :: (hp ++ anchor))) := by
        apply sum_congr rfl
        intro o _
        cases o <;> rfl
    _ = (1-rate A t anchor hp)*phi A t (hp ++ anchor) +
        rate A t anchor hp*step A t (hp ++ anchor) (phi A t) :=
      mean_split A t anchor hp (phi A t) _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (step_phi A ht ht' hA (hp ++ anchor))
        (rate_pos A t anchor hp).le
      linarith only [h]

/-- The statement starts at any local history and any remaining
proposal budget. In particular it applies after optional stopping. -/
theorem phase_phi (A : Board n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (anchor : Hist n) (T m B : ℕ)
    (hp : Hist n) :
    phaseMean A t anchor T m (fun u => phi A t (u ++ anchor)) B hp
      ≤ phi A t (hp ++ anchor) := by
  induction B generalizing hp with
  | zero => exact le_rfl
  | succ b ih =>
    simp only [phaseMean]
    split
    · exact le_rfl
    · exact (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih (advance hp o))
        (nonneg A t ht ht' (fun i j => (hA i j).1) anchor hp o)).trans
          (slot_phi A ht ht' hA anchor hp)

omit [NeZero n] in
theorem phase_scale (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    (c : ℝ) (f : Hist n → ℝ) (B : ℕ) (hp : Hist n) :
    phaseMean A t anchor T m (fun u => c * f u) B hp =
      c * phaseMean A t anchor T m f B hp := by
  induction B generalizing hp with
  | zero => rfl
  | succ b ih =>
    simp only [phaseMean]
    split
    · rfl
    · rw [mul_sum]
      apply sum_congr rfl
      intro o _
      rw [ih]
      ring

/-- Pointwise form also usable after iteration of several phases. -/
theorem threshold_indicator (A : Board n) (t : ℝ) (h : Hist n)
    {c : ℝ} (hc : 0 < c) :
    (if c < phi A t h then (1:ℝ) else 0) ≤ c⁻¹ * phi A t h := by
  by_cases H : c < phi A t h
  · rw [if_pos H, ← div_eq_inv_mul]
    exact (one_le_div hc).2 H.le
  · rw [if_neg H]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (mul_pos (ws_pos A t h) (zs_pos A t h)).le

theorem phase_markov (A : Board n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (anchor : Hist n) (T m B : ℕ)
    (hp : Hist n) {c : ℝ} (hc : 0 < c) :
    phaseMean A t anchor T m (fun u => if c < phi A t (u ++ anchor) then 1 else 0) B hp
      ≤ c⁻¹ * phi A t (hp ++ anchor) := by
  calc
    _ ≤ phaseMean A t anchor T m (fun u => c⁻¹ * phi A t (u ++ anchor)) B hp :=
      phase_mono A t anchor T m ht ht' (fun i j => (hA i j).1)
        (fun u => threshold_indicator A t (u ++ anchor) hc) _ _
    _ = _ := phase_scale _ _ _ _ _ _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (phase_phi A ht ht' hA anchor T m B hp)
      (inv_nonneg.mpr hc.le)

#print axioms phase_phi
#print axioms phase_markov
end
end Paper01.GapEndPhasePotential
