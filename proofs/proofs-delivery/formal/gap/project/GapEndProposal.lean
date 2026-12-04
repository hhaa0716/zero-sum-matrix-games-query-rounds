import GapEndWeights

/-! A single rejection-sampling candidate proposed from the row law at the
beginning of a phase.  `extra` stores the accepted pairs since that time,
newest first.  No positive-mass assumption on individual payoff entries
is required. -/
namespace Paper01.GapEndProposal
noncomputable section
open Finset Paper01.GapEnd
variable {n : ℕ} [NeZero n]

/-- Exact acceptance rate at the current simulated history. -/
def rate (A : Board n) (t : ℝ) (anchor extra : Hist n) : ℝ :=
  ws A t (extra ++ anchor) / ws A t anchor

def mass (A : Board n) (t : ℝ) (anchor extra : Hist n) :
    Option (Fin n × Fin n) → ℝ
  | none => 1-rate A t anchor extra
  | some (i,j) => rowP A t anchor i * w A t extra i * colP A t (extra++anchor) j

omit [NeZero n] in
theorem append_weight (A : Board n) (t : ℝ) (anchor extra : Hist n) (i : Fin n) :
    w A t (extra++anchor) i = w A t anchor i * w A t extra i := by
  simp only [w,rowScore,List.map_append,List.sum_append,mul_add,Real.exp_add]
  ring

omit [NeZero n] in
theorem gate_le_one (A : Board n) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (extra : Hist n) (i : Fin n) : w A t extra i ≤ 1 := by
  have score : 0 ≤ rowScore A extra i := by
    induction extra with
    | nil => simp [rowScore]
    | cons ij tail ih =>
      simpa only [rowScore,List.map_cons,List.sum_cons] using add_nonneg (hA i ij.2) ih
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith) (by linarith)) score)

theorem rate_pos (A : Board n) (t : ℝ) (anchor extra : Hist n) :
    0 < rate A t anchor extra := div_pos (ws_pos _ _ _) (ws_pos _ _ _)

theorem row_rate (A : Board n) (t : ℝ) (anchor extra : Hist n) (i : Fin n) :
    rowP A t anchor i * w A t extra i =
    rate A t anchor extra * rowP A t (extra++anchor) i := by
  unfold rowP rate
  rw [append_weight]
  field_simp [(ws_pos A t (extra++anchor)).ne', (ws_pos A t anchor).ne']

theorem rate_sum (A : Board n) (t : ℝ) (anchor extra : Hist n) :
    (∑ i, rowP A t anchor i * w A t extra i) = rate A t anchor extra := by
  simp_rw [row_rate]
  rw [← mul_sum, rowP_sum, mul_one]

theorem rate_le_one (A : Board n) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (anchor extra : Hist n) : rate A t anchor extra ≤ 1 := by
  rw [← rate_sum]
  calc
    _ ≤ ∑ i, rowP A t anchor i := sum_le_sum fun i _ =>
      mul_le_of_le_one_right (rowP_pos _ _ _ _).le (gate_le_one _ _ ht ht' hA _ _)
    _ = _ := rowP_sum _ _ _

theorem point (A : Board n) (t : ℝ) (anchor extra : Hist n) (i j : Fin n) :
    mass A t anchor extra (some (i,j)) =
    rate A t anchor extra * (rowP A t (extra++anchor) i * colP A t (extra++anchor) j) := by
  simp only [mass, row_rate, mul_assoc]

theorem normalized (A : Board n) (t : ℝ) (anchor extra : Hist n) (i j : Fin n) :
    mass A t anchor extra (some (i,j)) / rate A t anchor extra =
    rowP A t (extra++anchor) i * colP A t (extra++anchor) j := by
  rw [point]
  exact mul_div_cancel_left₀ _ (rate_pos _ _ _ _).ne'

theorem accepted_mass (A : Board n) (t : ℝ) (anchor extra : Hist n) :
    (∑ ij : Fin n × Fin n, mass A t anchor extra (some ij)) = rate A t anchor extra := by
  rw [Fintype.sum_prod_type]
  simp only [mass, ← mul_sum, colP_sum, mul_one, rate_sum]

theorem nonneg (A : Board n) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (anchor extra : Hist n) (o : Option (Fin n × Fin n)) :
    0 ≤ mass A t anchor extra o := by
  rcases o with _ | ⟨i,j⟩
  · exact sub_nonneg.mpr (rate_le_one _ _ ht ht' hA _ _)
  · exact (mul_pos (mul_pos (rowP_pos _ _ _ _) (w_pos _ _ _ _)) (colP_pos _ _ _ _)).le

theorem total (A : Board n) (t : ℝ) (anchor extra : Hist n) :
    ∑ o, mass A t anchor extra o = 1 := by
  rw [Fintype.sum_option,accepted_mass]
  change 1-rate A t anchor extra + rate A t anchor extra = 1
  ring

/-- Each raw proposal either leaves the committed history untouched or
performs a step of the target game. This identity also holds for the
continuation of an adaptively restarted phase. -/
theorem mean_split (A : Board n) (t : ℝ) (anchor extra : Hist n)
    (g : Hist n → ℝ) (u : ℝ) :
    (∑ o, mass A t anchor extra o *
       (match o with | none => u | some ij => g (ij :: (extra++anchor)))) =
      (1 - rate A t anchor extra)*u +
        rate A t anchor extra * GapEnd.step A t (extra++anchor) g := by
  rw [Fintype.sum_option]
  congr 1
  rw [Fintype.sum_prod_type]
  unfold GapEnd.step
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [point]
  ring

theorem harmonic (A : Board n) (t : ℝ) (anchor extra : Hist n) (k : ℕ)
    (g : Hist n → ℝ) :
    (∑ o, mass A t anchor extra o *
       (match o with
        | none => GapEnd.ev A t (k+1) (extra++anchor) g
        | some ij => GapEnd.ev A t k (ij::(extra++anchor)) g)) =
      GapEnd.ev A t (k+1) (extra++anchor) g := by
  rw [mean_split A t anchor extra (fun h => GapEnd.ev A t k h g)]
  simp only [GapEnd.ev]
  ring

#print axioms normalized
#print axioms total
#print axioms harmonic
end
end Paper01.GapEndProposal
