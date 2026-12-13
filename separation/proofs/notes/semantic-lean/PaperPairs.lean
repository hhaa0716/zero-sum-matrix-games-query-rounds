import NearRiskTrace

/-! A list of at most two possible row ranks can depend on the column
rank. Count inverse images of rank pairs on the actual permutation fibre.
No independence between addresses, or between successive queries, is used. -/
namespace Paper01.PaperSix
open Finset Lean01.UniformCompletion NearSamplingColumns
open scoped Classical
variable {n : ℕ}

theorem joint_count_two (S : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (m s : ℕ) (hm : m ≤ n) (hs : s ≤ m)
    (hR : ∀ j, ∀ a ∈ R j, a ∉ S) (h2 : ∀ j, (R j).card ≤ 2) (br bc : Equiv.Perm (Fin n)) (q : Fin n × Fin n) :
    ((wholeFiber S (upper m) br bc).filter (fun w => w.1.symm q.1 ∈ R (w.2.symm q.2) ∧ (w.2.symm q.2).val < s)).card *
      ((n-S.card)*m) ≤ (2*s)*(wholeFiber S (upper m) br bc).card := by
  classical
  let W := wholeFiber S (upper m) br bc
  let F (w : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := (w.1.symm q.1, w.2.symm q.2)
  let pairs := (lower (n:=n) s).biUnion fun j => (R j) ×ˢ ({j} : Finset (Fin n))
  have compat (a : Fin n × Fin n) :
      a ∈ pairs ↔ a.1 ∈ R a.2 ∧ a.2.val < s := by
    simp only [pairs, mem_biUnion, mem_product, mem_singleton, mem_lower]
    constructor
    · rintro ⟨j, hj, hi, he⟩
      subst j
      exact ⟨hi, hj⟩
    · exact fun h => ⟨a.2, h.2, h.1, rfl⟩
  have small : pairs.card ≤ 2*s := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ lower (n:=n) s, 2 := by
        apply sum_le_sum
        intro j _
        simpa using h2 j
      _ = _ := by simp [lower_card s (hs.trans hm), Nat.mul_comm]
  have subset : W.filter (fun w => w.1.symm q.1 ∈ R (w.2.symm q.2) ∧ (w.2.symm q.2).val < s) =
      W.filter (fun w => F w ∈ pairs) := by ext w; simp only [mem_filter, compat, F]
  have one (a : Fin n × Fin n) (ha : a ∈ pairs) :
      (W.filter (fun w => F w = a)).card * ((n-S.card)*m) ≤ W.card := by
    obtain ⟨hr, hcol⟩ := (compat a).mp ha
    have indexC : a.2 ∉ upper m := by
      rw [mem_upper]
      exact (lt_of_lt_of_le hcol hs).not_ge
    have same : W.filter (fun w => F w = a) = W.filter (fun w => (w.1 a.1,w.2 a.2) = q) := by
      ext w
      simp only [mem_filter,F,Prod.ext_iff,Equiv.symm_apply_eq]
      tauto
    rw [same]
    have h := full_cell_count S (upper m) br bc ⟨a.1,hR _ _ hr⟩ ⟨a.2,indexC⟩ q
    simpa only [Fintype.card_prod,remaining_card S,remaining_upper m hm] using h
  change (W.filter _).card * _ ≤ _ * W.card
  rw [subset, ← sum_card_fiberwise_eq_card_filter, sum_mul]
  calc
    _ ≤ ∑ _a ∈ pairs, W.card := sum_le_sum one
    _ ≤ _ := by simpa using Nat.mul_le_mul_right W.card small

#print axioms joint_count_two
end Paper01.PaperSix
