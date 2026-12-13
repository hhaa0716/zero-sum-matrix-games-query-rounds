import W4Finite
namespace Thin
open Complexity RangeProof Filter Real BinaryReduction.WholeWindow
open MeasureTheory Paper01 Paper01.Adaptive Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {s Q : ℝ}
def fullOnes (n : ℕ) : Matched.Board n := fun _ => true
def missing (j : Fin n) : Matched.Board n := fun c => decide (c.2 ≠ j)

theorem heavy_missing (j : Fin n) (y : Mix (Fin n)) (hs : s < 1/2)
    (win : Edge2.Secure s (Matched.matrix (missing j)) y) :
    1/2 < y.val j := by
  let p := Matched.pureRow j
  let A := Edge2.RealBoard (Matched.matrix (missing j))
  have a : A = Matched.table (missing j) := Matched.sameTable _
  have h : gameValue A ≤ 0 := by
    apply (bounds_value (x:=p) (y:=p) (l:=0) ?_ ?_).2
    · intro k
      rw [a]
      simp [mean,p,Matched.table,Matched.val,Matched.pureRow,missing]
      split <;> norm_num
    intro i
    rw [a]
    simp [mean,p,Matched.table,Matched.val,Matched.pureRow,missing]
    exact sum_nonpos (fun k _ => by split_ifs <;> norm_num)
  have r : mean y (A j) ≤ gameValue A + s := win j
  have t (k : Fin n) : y.val k * (A j k) = y.val k - (if k=j then y.val k else 0) := by
    rw [a]
    by_cases e : k=j <;> simp [Matched.table,Matched.val,missing,e]
  unfold mean at r
  simp only [t,sum_sub_distrib,y.property.2,sum_ite_eq',mem_univ,if_true] at r
  linarith

/-- On the all-ones input, successful play on a board with a missing
column needs either a read of that column or probability mass > 1/2
already assigned to it. This second possibility arises at most once. -/
theorem missing_count (ask : Matched.RuleB n) (out : Matched.Hist n → Mix (Fin n))
    (R : ℕ) (hs : s < 1/2) (S : Fin n → Prop)
    (h : ∀ j, S j → Edge2.Secure s (Matched.matrix (missing j))
      (out (Matched.history ask R (missing j)))) :
    (∑ j, if S j then (1:ℝ) else 0) ≤ (Matched.Reads ask R (fullOnes n):ℝ)+1 := by
  let tr := Matched.history ask R (fullOnes n)
  let I := (addresses tr).image Prod.snd
  let y := out tr
  let V := univ.filter (fun i => 1/2 < y.val i)
  have v : V.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    by_contra e
    have a := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j}:Finset (Fin n)))
      (fun k _ _ => y.property.1 k)
    rw [sum_pair e,y.property.2] at a
    linarith [(mem_filter.mp hi).2,(mem_filter.mp hj).2]
  have sub : univ.filter S ⊆ I ∪ V := by
    intro j hj
    by_cases seen : j∈I
    · exact mem_union_left _ seen
    have e : tr = Matched.history ask R (missing j) := by
      apply Matched.same
      intro c hc
      have d : c.2 ≠ j := fun eq => seen (mem_image.mpr ⟨c,hc,eq⟩)
      simp [fullOnes,missing,d]
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold y
    rw [e]
    exact heavy_missing _ _ hs (h _ (mem_filter.mp hj).2)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have le : (univ.filter S).card ≤ Matched.Reads ask R (fullOnes n)+1 :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le v))
  exact_mod_cast le

#print axioms heavy_missing
#print axioms missing_count
end
end Thin
