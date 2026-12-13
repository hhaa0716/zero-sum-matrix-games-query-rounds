import Edge2Tail
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.SetFamily.Shatter

/-! A Sauer--Shelah proof of the strict sign count, valid even with
degenerate columns. Separation is applied to a compact image of the simplex. -/
namespace Edge2
open Finset
noncomputable section
variable {m n : ℕ}

def column (B : Board m n) (j : Fin n) : Vec m :=
  fun i => bit (B i j)-1/2
def color (B : Board m n) (S : Finset (Fin n)) : Board m n :=
  fun i j => if j ∈ S then B i j else !(B i j)
def failed (s : ℝ) (B : Board m n) :=
  ¬∃ y : Vec n, Dist y ∧ ∀ i, |pay y (B i)-1/2| ≤ s
def Signs (X : Fin n → Vec m) (S : Finset (Fin n)) :=
  ∃ L : Vec m →ₗ[ℝ] ℝ, ∀ j, if j ∈ S then 0 < L (X j) else L (X j) < 0
def patterns (X : Fin n → Vec m) : Finset (Finset (Fin n)) := by
  classical exact univ.filter (Signs X)

theorem signsMem {X : Fin n → Vec m} {S : Finset (Fin n)} :
    S ∈ patterns X ↔ Signs X S := by simp [patterns]

theorem shatterIndep (X : Fin n → Vec m) (S : Finset (Fin n))
    (h : (patterns X).Shatters S) : LinearIndependent ℝ (fun j : S => X j.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g zero
  let T := univ.filter (fun j : S => 0 < g j)
  have sub : T.image Subtype.val ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.property
  obtain ⟨U,hU,eq⟩ := h sub
  obtain ⟨L,hl⟩ := signsMem.mp hU
  have label (j : S) : j.val ∈ U ↔ 0 < g j := by
    rw [← show (j.val ∈ S ∩ U) ↔ j.val ∈ U by simp [j.property],eq]
    simp [T]
  have pos (j : S) (ne : g j ≠ 0) : 0 < g j * L (X j.val) := by
    have e := hl j.val
    rw [if_congr (label j) rfl rfl] at e
    rcases lt_or_gt_of_ne ne with neg|gt
    · rw [if_neg (not_lt.mpr neg.le)] at e
      exact mul_pos_of_neg_of_neg neg e
    · rw [if_pos gt] at e
      exact mul_pos gt e
  have le (j : S) (_ : j ∈ univ) : 0 ≤ g j * L (X j.val) := by
    by_cases ne : g j = 0
    · rw [ne,zero_mul]
    · exact (pos j ne).le
  have e := congrArg L zero
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
  intro j
  by_contra ne
  exact (pos j ne).ne' ((sum_eq_zero_iff_of_nonneg le).mp e j (mem_univ j))

theorem countPatterns (X : Fin n → Vec m) :
    (patterns X).card ≤ ∑ k ∈ Iic m, n.choose k := by
  have hv : (patterns X).vcDim ≤ m := by
    apply Finset.sup_le
    intro S h
    have e := (shatterIndep X S (mem_shatterer.mp h)).fintype_card_le_finrank
    simpa [Vec,Module.finrank_pi] using e
  have le := (card_le_card_shatterer (patterns X)).trans card_shatterer_le_sum_vcDim
  rw [Fintype.card_fin] at le
  exact le.trans (sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hv) (by intros;omega))

def weights (X : Fin n → Vec m) : Vec n →ₗ[ℝ] Vec m where
  toFun y := ∑ j, y j • X j
  map_add' y z := by simp [add_smul,sum_add_distrib]
  map_smul' a y := by simp [Finset.smul_sum,mul_smul]

theorem zeroFits (B : Board m n) {s : ℝ} (hs : 0 ≤ s)
    (hy : 0 ∈ weights (column B) '' stdSimplex ℝ (Fin n)) : ¬failed s B := by
  obtain ⟨y,mem,eq⟩ := hy
  apply not_not.mpr
  refine ⟨y,mem,?_⟩
  intro i
  have hi := congrFun eq i
  change (∑ j, y j • column B j) i = 0 at hi
  rw [Finset.sum_apply] at hi
  simp only [Pi.smul_apply,smul_eq_mul,column,mul_sub,sum_sub_distrib,← sum_mul,mem.2,
    one_mul] at hi
  unfold pay
  rw [hi,abs_zero];exact hs

theorem strictSigns (B : Board m n) {s : ℝ} (hs : 0 ≤ s) (S : Finset (Fin n))
    (bad : failed s (color B S)) : S ∈ patterns (column B) := by
  have out : 0 ∉ weights (column (color B S)) '' stdSimplex ℝ (Fin n) :=
    fun h => zeroFits _ hs h bad
  let A := weights (column (color B S))
  have cc := (convex_stdSimplex ℝ (Fin n)).linear_image A
  have hc := ((isCompact_stdSimplex ℝ (Fin n)).image A.continuous_of_finiteDimensional).isClosed
  obtain ⟨L,t,lo,sep⟩ := geometric_hahn_banach_point_closed cc hc out
  rw [map_zero] at lo
  apply signsMem.mpr
  refine ⟨L.toLinearMap,?_⟩
  intro j
  let y (i : Fin n) : ℝ := if i=j then 1 else 0
  have mem : y ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_,?_⟩
    · unfold y;split <;> norm_num
    · simp [y]
  have ec : A y = column (color B S) j := by
    change (∑ i, y i • column (color B S) i) = _
    simp [y,ite_smul]
  have b := lo.trans (sep _ ⟨y,mem,ec⟩)
  by_cases e : j ∈ S
  · have z : column (color B S) j = column B j := by
      funext i; simp [column,color,e]
    rw [z] at b
    rw [if_pos e];exact b
  · have z : column (color B S) j = -column B j := by
      funext i
      cases eq : B i j <;> norm_num [column,color,e,eq,bit]
    rw [z,map_neg] at b
    rw [if_neg e];exact neg_pos.mp b

#print axioms countPatterns
#print axioms strictSigns
end
end Edge2
