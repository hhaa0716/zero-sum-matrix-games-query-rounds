import ZeroPublicScale
import GroupedQueryUpper

/-! Public quotas under the amplified confidence allocation and verifier. -/
namespace Paper01.Upper.ZeroPublicSchedule
open Finset StageBudget GroupedParameters LasVegasActual

theorem public_entries {n : ℕ} (hn : 1<n) {a s : ℝ} (ha : 0<a) (ha1 : a<1)
    (hs : 0<s) (hs1 : s<1) :
    ((∑ j ∈ range (stages (s/2) (half_pos hs)),
      DenseSchedule.queryStage n (H a) a (κ a) (adjusted n a s) j : ℕ):ℝ) +
      2*(n:ℝ)*verifierCount n s + 1 ≤ ZeroPublicScale.queryFactor a * GroupedUniformRates.scale n a s := by
  rw [Nat.cast_sum]
  apply le_trans _ (ZeroPublicScale.entries (by omega : 0<n) ha hs hs1)
  apply add_le_add_left
  apply add_le_add_left
  exact LasVegasRates.total_cost hn ha ha1 (half_pos hs) (by linarith)

theorem public_batches {n : ℕ} (hn : 1<n) (a : ℝ) (ha : 0<a) {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ((GroupedQueryUpper.length n a (s/2) (half_pos hs) + 2 : ℕ):ℝ) ≤ ZeroPublicScale.batchFactor a / Real.sqrt s := by
  have h := GroupedUniformRates.batch_budget n a (s/2) ha (half_pos hs) (by linarith)
  have hsum : (GroupedQueryUpper.length n a (s/2) (half_pos hs):ℝ) ≤
      GroupedUniformRates.batchFactor a / Real.sqrt (s/2) := by
    simpa only [GroupedQueryUpper.length,if_neg (by omega : n≠1)] using h
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact (add_le_add_left hsum 2).trans (ZeroPublicScale.batches a hs hs1)

#print axioms public_entries
#print axioms public_batches
end Paper01.Upper.ZeroPublicSchedule
