import S4Base

namespace Thin
open Finset Batch2 BinaryReduction.FrontTwoBatch
noncomputable section
variable {n J T L k : ℕ} {u v : Requests n J} {a b : Grid n J}

def splice (u v : Requests n J) (T : ℕ) : Requests n J :=
  fun a j => if j < T then u a j else v a (j-T)

theorem splice_left (h : k ≤ T) (e : agree (splice u v T) a b k) : agree u a b k := by
  intro j hj c hc
  apply e j hj c
  rwa [splice,if_pos (hj.trans_le h)]

theorem splice_old (e : agree (splice u v T) a b (T+k)) : agree u a b T :=
  splice_left (v:=v) le_rfl (fun j hj => e j (by omega))

theorem splice_at (u v : Requests n J) (a : Grid n J) (T k : ℕ) :
    splice u v T a (T+k) = v a k := by simp [splice]

theorem splice_rest (e : agree (splice u v T) a b (T+k)) : agree v a b k := by
  intro j hj c hc
  apply e (T+j) (by omega) c
  rwa [splice_at]

theorem splice_paid (u v : Requests n J) (a : Grid n J) (T k : ℕ) :
    paid (splice u v T) a (T+k) = paid u a T + paid v a k := by
  rw [paid,sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [splice,if_pos (mem_range.mp hi)]
  · apply sum_congr rfl
    intro i _
    rw [splice_at]

theorem splice_causal (old : causal u T)
    (step : ∀ i < L, ∀ a b, agree u a b T → agree v a b i → v a i = v b i) :
    causal (splice u v T) (T+L) := by
  intro i hi a b e
  by_cases h : i < T
  · rw [splice,if_pos h,splice,if_pos h]
    exact old i h a b (splice_left h.le e)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [splice_at,splice_at]
  exact step k (by omega) a b (splice_old e) (splice_rest e)

#print axioms splice_paid
#print axioms splice_causal
end
end Thin
