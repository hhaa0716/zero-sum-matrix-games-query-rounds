import DenseSchedule
import DenseDrawRound

/-! The same integer counts serve the grouped sampling, its confidence
allocation, and its entry budget at every visited precision. -/
namespace Paper01.Upper.GroupedParameters
open Finset Paper01.DrawCounts DenseConfidence StageBudget
noncomputable section

def H (a : ℝ) : ℕ := ⌈1/a⌉₊+1
def κ (a : ℝ) : ℝ := 2*(H a:ℝ)*(8/a)
def steps (a e : ℝ) : ℕ := ⌈Real.sqrt (κ a/e)⌉₊
def delta (a e : ℝ) : ℝ := e/(16*((H a:ℝ)+1))
def η (n : ℕ) (a e : ℝ) : ℝ := (n:ℝ)^(-a)/(steps a e:ℝ)
def allowance (a s : ℝ) : ℝ := xi (eventCoefficient (H a) (κ a)) s
def survey (n : ℕ) (a e ξ : ℝ) : ℕ := rowDraws n (netSize n (delta a e)) (η n a e) ξ
def columns (n : ℕ) (a e ξ : ℝ) : ℕ :=
  columnDraws n (netSize n (delta a e)) ((2:ℝ)^clippingExponent n a) (delta a e) ξ
/-- Grouped prefix atoms use the type Fin (k+1). -/
def k (n : ℕ) (a e ξ : ℝ) : ℕ := empiricalDraws n (delta a e) ξ - 1

theorem kappa_pos {a : ℝ} (ha : 0 < a) : 0 < κ a := by
  unfold κ H
  positivity

theorem steps_pos {a e : ℝ} (ha : 0 < a) (he : 0 < e) : 0 < steps a e := by
  exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (div_pos (kappa_pos ha) he))

theorem delta_pos {a e : ℝ} (he : 0 < e) : 0 < delta a e := by
  unfold delta
  positivity

theorem eta_pos {n : ℕ} (hn : 0 < n) {a e : ℝ} (ha : 0 < a) (he : 0 < e) : 0 < η n a e := by
  exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) (by exact_mod_cast steps_pos ha he)

theorem allowance_range (a : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < allowance a s ∧ allowance a s < 1 := by
  have hc := eventCoefficient_nonneg (H a) (κ a)
  refine ⟨xi_pos hc hs, ?_⟩
  unfold allowance xi
  apply (div_lt_iff₀ (by linarith)).2
  linarith

theorem empirical_count {n : ℕ} [NeZero n] {a e ξ : ℝ} (he : 0 < e) (hξ : 0 < ξ)
    (hξ1 : ξ < 1) : k n a e ξ+1 = empiricalDraws n (delta a e) ξ := by
  have h := Paper01.DenseDrawRound.empiricalDraws_pos (n := n) (delta_pos (a := a) he) hξ hξ1
  unfold k
  omega

theorem empirical_entropy {n : ℕ} [NeZero n] {a e ξ : ℝ} (he : 0 < e) (hξ : 0 < ξ)
    (hξ1 : ξ < 1) : Real.log (2*(n:ℝ)/ξ) ≤ 2*(k n a e ξ+1:ℕ)*(delta a e)^2 := by
  rw [empirical_count he hξ hξ1]
  exact empirical_budget (Nat.pos_of_ne_zero (NeZero.ne n)) (delta_pos he) hξ

theorem survey_entropy {n : ℕ} [NeZero n] {a e : ℝ} (ha : 0 < a) (he : 0 < e) (ξ : ℝ) :
    (netSize n (delta a e) : ℝ)*Real.log n - Real.log ξ ≤
      (survey n a e ξ : ℝ)*η n a e :=
  row_budget (eta_pos (NeZero.pos n) ha he)

theorem columns_entropy {n : ℕ} [NeZero n] (a : ℝ) {e : ℝ} (he : 0 < e) (ξ : ℝ) :
    Real.log ((2*(n:ℝ)+1)^(netSize n (delta a e)) * n) - Real.log ξ ≤
      (columns n a e ξ : ℝ) * (delta a e / (4*(2:ℝ)^clippingExponent n a)) :=
  column_family_budget (NeZero.pos n) (by positivity) (delta_pos he)

theorem stage_entries {n : ℕ} [NeZero n] (a ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) (j : ℕ) :
    let e := tolerance j
    n*steps a e*(H a*survey n a e ξ + columns n a e ξ + 2*(k n a e ξ+1)) =
    DenseSchedule.queryStage n (H a) a (κ a) ξ j := by
  dsimp only
  rw [empirical_count (n := n) (a := a) (e := tolerance j)
    (div_pos (width_pos j) (by norm_num)) hξ hξ1]
  simp only [DenseSchedule.queryStage, DenseSchedule.inner, steps, delta, η, survey, columns]
  ac_rfl

theorem failure_sum {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hs1 : s < 1) :
    (∑ j ∈ range (stages s hs), (steps a (tolerance j):ℝ) * ((H a:ℝ)+3)*allowance a s) ≤ 1/6 := by
  have h := event_budget (H a) (kappa_pos ha).le hs hs1
  have eq : (∑ j ∈ range (stages s hs), (steps a (tolerance j):ℝ) * ((H a:ℝ)+3)) =
      eventCount (H a) (κ a) s hs := by
    simp only [eventCount, Nat.cast_sum, trialBatches, Nat.zero_add, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, steps, mul_comm]
  rw [← sum_mul, eq]
  exact h

#print axioms empirical_entropy
#print axioms stage_entries
#print axioms failure_sum
end
end Paper01.Upper.GroupedParameters
