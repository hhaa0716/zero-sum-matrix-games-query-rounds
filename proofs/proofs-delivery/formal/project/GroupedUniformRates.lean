import GroupedParameters
import DenseSchedule

/-! Uniform constants for the grouped algorithm’s actual public budgets.
The one-cell fallback is charged within the same estimates. The constants
do not depend on either precision or dimension. -/
namespace Paper01.Upper.GroupedUniformRates

open Finset GroupedParameters StageBudget
noncomputable section

def batchFactor (a : ℝ) : ℝ :=
  ((0:ℝ)+3*(Real.sqrt (κ a)+1)) *
    (Real.sqrt (8/5)/(Real.sqrt (8/5)-1)) * Real.sqrt 8

def queryFactor (a : ℝ) : ℝ := max 1 (DenseSchedule.queryCoefficient (H a) (κ a))

def scale (n : ℕ) (a s : ℝ) : ℝ :=
  (n:ℝ)^(1+a)*s^(-(7/2:ℝ))*(Real.log (2*(n:ℝ)/s))^2

theorem active_count {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : 0 < stages s hs := by
  by_contra! he
  have zero : stages s hs = 0 := Nat.eq_zero_of_le_zero he
  have lt := stopped hs
  rw [zero] at lt
  exact hs1.not_ge (by simpa [width] using lt)

theorem batch_factor_pos {a : ℝ} (ha : 0 < a) : 0 < batchFactor a := by
  have hr : 1 < Real.sqrt (8/5:ℝ) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (1:ℝ)) (by norm_num : (1:ℝ) < 8/5)
  have hκ := kappa_pos ha
  unfold batchFactor
  positivity

theorem batch_budget (n : ℕ) (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hs1 : s < 1) :
    ((if n = 1 then 1 else ∑ j ∈ range (stages s hs), 3*steps a (tolerance j) : ℕ):ℝ) ≤
      batchFactor a / Real.sqrt s := by
  let R := fun j => 3*steps a (tolerance j)
  have active := active_count hs hs1
  have start : 0 < steps a (tolerance 0) := steps_pos ha (div_pos (width_pos _) (by norm_num))
  have one : 1 ≤ ∑ j ∈ range (stages s hs), R j := by
    have h := single_le_sum (f:= R) (fun i _ => Nat.zero_le (R i)) (mem_range.mpr active)
    change 3 * steps a (tolerance 0) ≤ _ at h
    omega
  have bound : (if n=1 then 1 else ∑ j ∈ range (stages s hs), R j) ≤ ∑ j ∈ range (stages s hs), R j := by
    split <;> first | exact one | exact le_rfl
  apply (show (↑(if n=1 then 1 else ∑ j ∈ range (stages s hs), R j):ℝ) ≤
    ↑(∑ j ∈ range (stages s hs), R j) by exact_mod_cast bound).trans
  rw [Nat.cast_sum]
  simpa only [trialBatches, Nat.zero_add, R, steps, batchFactor, Nat.cast_zero, Nat.cast_ofNat] using
    (rounded_batch_bound 0 3 hs hs1 (kappa_pos ha).le)

theorem entry_budget {n : ℕ} (hn : 0 < n) (a s : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hs : 0 < s) (hs1 : s < 1) :
    (↑(min (n^2) (if n=1 then 1 else ∑ j ∈ range (stages s hs),
        DenseSchedule.queryStage n (H a) a (κ a) (allowance a s) j)) : ℝ) ≤
      min ((n:ℝ)^2) (queryFactor a * scale n a s) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let Q := DenseSchedule.queryStage n (H a) a (κ a) (allowance a s)
  let N := stages s hs
  have hN := active_count hs hs1
  have start : 0 < steps a (tolerance 0) := steps_pos ha (div_pos (width_pos _) (by norm_num))
  obtain ⟨hξ,hξ1⟩ := allowance_range a hs hs1
  have heq := stage_entries (n:=n) a (allowance a s) hξ hξ1 0
  have hQ : 0 < Q 0 := by
    change 0 < DenseSchedule.queryStage _ _ _ _ _ _
    rw [← heq]
    exact Nat.mul_pos (Nat.mul_pos hn start) (by omega)
  have single : 1 ≤ ∑ j ∈ range N, Q j :=
    hQ.trans_le (single_le_sum (f:=Q) (fun j _ => Nat.zero_le (Q j)) (mem_range.mpr hN))
  have bound : (if n=1 then 1 else ∑ j ∈ range N, Q j) ≤ ∑ j ∈ range N, Q j := by
    split <;> first | exact single | exact le_rfl
  change ((min (n^2) (if n=1 then 1 else ∑ j ∈ range N, Q j):ℕ):ℝ) ≤ _
  rw [Nat.cast_min, Nat.cast_pow]
  apply min_le_min le_rfl
  apply (show (↑(if n = 1 then 1 else ∑ j ∈ range N, Q j):ℝ) ≤ ↑(∑ j ∈ range N, Q j)
    by exact_mod_cast bound).trans
  rw [Nat.cast_sum]
  have big := DenseSchedule.grouped_query_budget n (H a) hn ha.le ha1.le (kappa_pos ha).le hs hs1
  apply (show (∑ j ∈ range N, (Q j:ℝ)) ≤
      DenseSchedule.queryCoefficient (H a) (κ a) * scale n a s by
    simpa only [Q, N, allowance, scale, mul_assoc] using big).trans
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by unfold scale; positivity)

#print axioms batch_budget
#print axioms entry_budget
end
end Paper01.Upper.GroupedUniformRates


