import Q5Ledger

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Paper01.Upper.IntervalSolver
variable {T : ℕ} {d L H : ℝ}

def blend (hT : 0<T) (F : ℕ → Mix (Fin n)) : Mix (Fin n) :=
  ⟨fun i => (∑ t ∈ range T,(F t).val i)/T, by
    constructor
    · exact fun i => div_nonneg (sum_nonneg fun t _ => (F t).property.1 i) (by positivity)
    rw [←sum_div,sum_comm]
    have h (t : ℕ) : ∑ i,(F t).val i = 1 := (F t).property.2
    simp only [h,sum_const,card_range,nsmul_eq_mul,mul_one,div_self (by positivity : (T:ℝ) ≠ 0)]⟩

theorem blend_mean (hT : 0<T) (F : ℕ → Mix (Fin n)) (g : Fin n → ℝ) :
    mean (blend hT F) g = (∑ t ∈ range T,mean (F t) g)/T := by
  simp only [mean,blend,div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [sum_comm]

def solve (hM : 0<M) (hT : 0<T) (B : Book n M) : Answer n :=
  let avg := total B T Piece.z / T
  let p : Mix (Fin M) := ⟨uniform M,uniform_prob hM⟩
  ⟨avg,avg,blend hT (fun t => push (fun j => ((B.trace t).path j).1) p),
    blend hT (fun t => push (fun j => ((B.trace t).path j).2) p)⟩

variable [NeZero n] {A : Board n} {D u : Finset (Label n)} {B : Book n M}
theorem Ledger.row (h : Ledger A D u T d L H B) (hM : 0<M) (hT : 0<T)
    (i : Fin n) :
    mean (solve hM hT B).col (realGame A i) - (solve hM hT B).lo =
      total B T (fun p => dev A p.path (true,i)) / T := by
  simp only [solve,blend_mean,push_mean,total,←sub_div,←sum_sub_distrib,row_dev]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [h.center t (mem_range.mp ht)]

theorem Ledger.col (h : Ledger A D u T d L H B) (hM : 0<M) (hT : 0<T)
    (i : Fin n) :
    (solve hM hT B).lo - mean (solve hM hT B).row (fun j => realGame A j i) =
      total B T (fun p => dev A p.path (false,i)) / T := by
  simp only [solve,blend_mean,push_mean,total,←sub_div,←sum_sub_distrib,col_dev hM]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [h.center t (mem_range.mp ht)]

omit [NeZero n] in
theorem restrict_card {u : Finset (Label n)} {v : Finset (Fin n)} (b : Bool)
    (h : ∀ i ∈ v,(b,i) ∈ u) : v.card ≤ u.card := by
  have small : v.image (fun i => (b,i)) ⊆ u := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h j hj
  simpa only [card_image_of_injective _ (show Function.Injective (fun i : Fin n => (b,i))
    from fun _ _ eq => (Prod.mk.inj eq).2)] using card_le_card small

theorem Ledger.hybrid {rows cols : Finset (Fin n)}
    (h : Ledger A (prescribed rows cols) u T d L H B) (hM : 0<M) (hT : 0<T)
    (big : 2 ≤ T*d) (few : (T:ℝ)*H ≤ (n:ℝ)^(0.8:ℝ)) :
    Hybrid (5*d) rows cols (realGame A) (solve hM hT B) := by
  have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have dz (i) (hi : i ∈ prescribed rows cols) :
      total B T (fun p => dev A p.path i) / T ≤ 5*d := by
    rw [div_le_iff₀ tp]
    have one : mark (i ∈ B.live) ≤ 1 := by unfold mark;split <;> norm_num
    linarith [h.labels i hi]
  obtain ⟨v,size,ok⟩ := h.few
  have vn := size.trans few
  have low (i) (hi : i ∉ v) : total B T (fun p => dev A p.path i) / T ≤ 5*d := by
    rw [div_le_iff₀ tp];linarith [ok i hi]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have mass : weight (cmp A) B.live ≤ 2 := (weight_le (cmp_light A)
      (subset_univ _)).trans (cmp_light A).2
    change |total B T Piece.z/T - gameValue (realGame A)| ≤ _
    rw [div_sub' tp.ne',abs_div,abs_of_pos tp,div_le_iff₀ tp]
    linarith [h.value]
  · intro i hi
    apply sub_le_iff_le_add'.mp
    rw [h.row hM hT]
    exact dz _ (mem_union_left _ (mem_image_of_mem _ hi))
  · intro i hi
    apply sub_le_comm.mp
    rw [h.col hM hT]
    exact dz _ (mem_union_right _ (mem_image_of_mem _ hi))
  · apply le_trans _ vn
    apply Nat.cast_le.mpr
    apply restrict_card true
    intro i hi
    by_contra no
    linarith [(mem_filter.mp hi).2,h.row hM hT i,low _ no]
  · apply le_trans _ vn
    apply Nat.cast_le.mpr
    apply restrict_card false
    intro i hi
    by_contra no
    linarith [(mem_filter.mp hi).2,h.col hM hT i,low _ no]

#print axioms Ledger.hybrid
end
end Review

