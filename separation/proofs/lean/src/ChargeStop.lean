import BaseT
import HybBase

namespace Matched.Center
open Finset Real
open scoped Classical
noncomputable section

variable {n q : ℕ} {t : DT n} {S : Finset (Cell n)} {r x : ℝ}

/-- Stop at the first prefix whose observed charge strictly exceeds T. -/
def stop (v : Row n) (T : ℝ) (S : Finset (Cell n)) : DT n → DT n
  | .done z => if T < charge v S then .done 0 else .done z
  | .read c y z => if T < charge v S then .done 0 else
      .read c (stop v T (insert c S) y) (stop v T (insert c S) z)

/-- In the clock for row i, the i-th bias is set to zero. -/
def star (v : Row n) (T : ℝ) (i : Fin n) (t : DT n) (A : Board n) :=
  reads i (observed ∅ (stop (Function.update v i 0) T ∅ t) A)

theorem stop_ok (v : Row n) (T : ℝ) (ok : Ok S q t) : Ok S q (stop v T S t) := by
  induction ok with
  | done h =>
    rw [stop]; split
    · exact .done (by norm_num)
    exact .done h
  | read h _ _ ih1 ih2 =>
    rw [stop]; split
    · exact .done (by norm_num)
    exact .read h ih1 ih2


private theorem stop_observed_length (ok : Ok S q t) (A : Board n) :
    S ⊆ observed S t A ∧ (observed S t A).card ≤ S.card+q := by
  induction ok with
  | done _ => simp [observed]
  | @read S q c _ _ hc _ _ ih1 ih2 =>
    rw [card_insert_of_notMem hc] at ih1 ih2
    rw [observed]
    split
    · exact ⟨(subset_insert _ _).trans ih1.1, by omega⟩
    exact ⟨(subset_insert _ _).trans ih2.1, by omega⟩

private theorem stop_prefix (v : Row n) (T : ℝ) (ok : Ok S q t) (A : Board n) :
    observed S (stop v T S t) A ⊆ observed S t A ∧
    min T (charge v (observed S t A)) ≤ charge v (observed S (stop v T S t) A) := by
  induction ok with
  | done _ => rw [stop]; split <;> simp [observed]
  | @read S q c y z hc hy hz ihy ihz =>
    rw [stop]; split
    · rename_i h
      exact ⟨(stop_observed_length (.read hc hy hz) A).1,(min_le_left _ _).trans h.le⟩
    rw [observed,observed]
    split
    · exact ihy
    exact ihz

private theorem stop_prefix_zero (v : Row n) (T : ℝ) (i : Fin n)
    (ok : Ok S q t) (A : Board n) :
    observed S (stop v T S t) A ⊆ observed S (stop (Function.update v i 0) T S t) A := by
  induction ok with
  | done _ =>
    rw [stop,stop]
    split <;> split <;> simp [observed]
  | @read S q c y z hc hy hz ihy ihz =>
    rw [stop]
    split
    · exact (stop_observed_length
        (stop_ok (Function.update v i 0) T (.read hc hy hz)) A).1
    rename_i h
    have le : charge (Function.update v i 0) S ≤ charge v S := by
      have e := charge_update v i (v i) S
      rw [Function.update_eq_self] at e
      exact (le_add_of_nonneg_right (mul_nonneg (reads_bounds i S).1 (sq_nonneg _))).trans_eq e.symm
    rw [stop,if_neg (not_lt_of_ge (le.trans (le_of_not_gt h))),observed,observed]
    split
    · exact ihy
    exact ihz

private theorem stop_cap_aux (v : Row n) (T : ℝ) (ok : Ok S q t)
    (hv : ∀ j, |v j| ≤ r) (hS : charge v S ≤ T + r^2) (A : Board n) :
    charge v (observed S (stop v T S t) A) ≤ T + r^2 := by
  induction ok with
  | done _ => rw [stop]; split <;> exact hS
  | @read S q c y z hc _ _ ihy ihz =>
    rw [stop]; split
    · exact hS
    rename_i h
    have hs : charge v (insert c S) ≤ T + r^2 := by
      rw [charge_ins v hc]
      exact add_le_add (le_of_not_gt h) (sq_le_sq.mpr ((hv c.1).trans (le_abs_self r)))
    rw [observed]
    split
    · exact ihy hs
    exact ihz hs

theorem stop_cap (i : Fin n) (v : Row n) (T : ℝ) (ok : Ok ∅ q t)
    (ht : 0 ≤ T) (hv : ∀ j, |v j| ≤ r) (hx : |x| ≤ r) (A : Board n) :
    charge (Function.update v i x) (observed ∅ (stop (Function.update v i 0) T ∅ t) A) ≤
       T + ((n:ℝ)+1)*r^2 := by
  have hu (j : Fin n) : |Function.update v i 0 j| ≤ r := by
    by_cases h : j = i
    · simp only [h,Function.update_self,abs_zero]
      exact (abs_nonneg x).trans hx
    rw [Function.update_of_ne h]
    exact hv _
  rw [charge_update]
  have h := stop_cap_aux _ T ok hu
    (by simpa [charge] using add_nonneg ht (sq_nonneg r)) A
  have e := reads_bounds i (observed ∅ (stop (Function.update v i 0) T ∅ t) A)
  have hx2 : x^2 ≤ r^2 := sq_le_sq.mpr (hx.trans (le_abs_self r))
  linarith only [h,mul_le_mul e.2 hx2 (sq_nonneg x) (Nat.cast_nonneg _)]

private theorem stop_row_linear (f : Fin n → ℝ) (S : Finset (Cell n)) :
    ∑ i, f i * reads i S = ∑ c ∈ S, f c.1 := by
  have e (i : Fin n) : f i * reads i S = ∑ c ∈ S, if c.1=i then f i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,reads,mul_comm]
  simp only [e]
  rw [sum_comm]
  simp

private theorem stop_row_mono (i : Fin n) {S R : Finset (Cell n)} (h : S ⊆ R) :
    reads i S ≤ reads i R := by
  unfold reads
  exact_mod_cast card_le_card (filter_subset_filter (fun c => c.1 = i) h)

theorem star_sum (v : Row n) (T : ℝ) (ok : Ok ∅ q t) (A : Board n) :
    ∑ i, star v T i t A ≤ q := by
  have h : ∑ i, star v T i t A ≤ ∑ i, reads i (observed ∅ t A) :=
    sum_le_sum (fun i _ => stop_row_mono i (stop_prefix (Function.update v i 0) T ok A).1)
  refine h.trans ?_
  have e := stop_row_linear (fun _ => 1) (observed ∅ t A)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at e
  rw [e]
  have hlen := (stop_observed_length ok A).2
  simp only [card_empty,zero_add] at hlen
  exact_mod_cast hlen

theorem star_limit (v : Row n) (T : ℝ) (ok : Ok ∅ q t) (_ht : 0 ≤ T) (A : Board n) :
    min T (charge v (observed ∅ t A)) ≤ ∑ i, (v i)^2 * star v T i t A := by
  refine (stop_prefix v T ok A).2.trans ?_
  rw [charge,← stop_row_linear (fun i => (v i)^2)]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (stop_row_mono i (stop_prefix_zero v T i ok A)) (sq_nonneg _))

#print axioms stop_ok
#print axioms stop_cap
#print axioms star_sum
#print axioms star_limit
end
end Matched.Center
