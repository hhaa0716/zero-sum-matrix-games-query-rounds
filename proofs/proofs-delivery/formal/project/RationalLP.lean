import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Paper01.RationalLP
open Set Finset Module

/-- A rational-linear retraction preserving the positivity of any prescribed
finite list of positive real quantities. The possible loss of order away from
the prescribed slacks has no effect on the finitely many constraints. -/
theorem positive_retraction (S : Finset ℝ) (hs : ∀ r ∈ S, 0 < r) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ r ∈ S, 0 < f r := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let U (r : ℝ) : Set (I → ℝ) := {z | 0 < b.constr ℚ z r}
  have ou (r : ℝ) : IsOpen (U r) := by
    apply isOpen_lt continuous_const
    simp only [Basis.constr_apply, Finsupp.sum]
    fun_prop
  let W := ⋂ r ∈ (insert 1 S : Finset ℝ), U r
  have ow : IsOpen W := isOpen_biInter_finset fun i _ => ou i
  have ident : b.constr ℚ (fun i => b i) = LinearMap.id := b.constr_eq ℚ fun _ => rfl
  have wb : (fun i => b i) ∈ W := by
    simp only [W, Set.mem_iInter]
    intro r hr
    change 0 < b.constr ℚ (fun i => b i) r
    rw [ident]
    rcases Finset.mem_insert.mp hr with rfl | h
    · exact zero_lt_one
    · exact hs _ h
  have dense : DenseRange (fun (z : I → ℚ) i => (z i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨z,hz⟩ := dense.exists_mem_open ow ⟨_, wb⟩
  let l : ℝ →ₗ[ℚ] ℚ := b.constr ℚ z
  have eq (r : ℝ) : (l r : ℝ) = b.constr ℚ (fun i => (z i : ℝ)) r := by
    simp [l, Basis.constr_apply, Finsupp.sum, Rat.smul_def]
  have hpos (r : ℝ) (hr : r ∈ insert 1 S) : 0 < l r := by
    have h := (Set.mem_iInter.mp (Set.mem_iInter.mp hz r)) hr
    change 0 < b.constr ℚ (fun i => (z i : ℝ)) r at h
    rw [← eq] at h
    exact_mod_cast h
  have pos1 : 0 < l 1 := hpos 1 (Finset.mem_insert_self ..)
  refine ⟨(l 1)⁻¹ • l, ?_, ?_⟩
  · simp [pos1.ne']
  · intro r hr
    change 0 < (l 1)⁻¹ * l r
    exact mul_pos (inv_pos.mpr pos1) (hpos r (Finset.mem_insert_of_mem hr))

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def slack (A : I → J → ℚ) (b : I → ℚ) (x : J → ℝ) (i : I) : ℝ :=
  b i - ∑ j, (A i j : ℝ) * x j

/-- Real solutions of arbitrary rational systems of finitely many affine
inequalities can be replaced by rational solutions on the very same face. -/
theorem rational_same_face (A : I → J → ℚ) (b : I → ℚ) (x : J → ℝ)
    (hx : ∀ i, 0 ≤ slack A b x i) :
    ∃ y : J → ℚ, ∀ i, 0 ≤ slack A b (fun j => (y j : ℝ)) i ∧
      (slack A b (fun j => (y j : ℝ)) i = 0 ↔ slack A b x i = 0) := by
  classical
  let S := (Finset.univ.image (slack A b x)).filter (0 < ·)
  obtain ⟨f,hone,hs⟩ := positive_retraction S (fun _ hh => (mem_filter.mp hh).2)
  have smul (a : ℚ) (r : ℝ) : f ((a : ℝ)*r) = a*f r := by
    simpa only [Rat.smul_def, Rat.cast_id] using f.map_smul a r
  have fix (a : ℚ) : f (a : ℝ) = a := by simpa [hone] using smul a 1
  have eq (i : I) : (f (slack A b x i) : ℝ) = slack A b (fun j => (f (x j) : ℝ)) i := by
    simp [slack, fix, smul]
  refine ⟨fun j => f (x j), fun i => ?_⟩
  rw [← eq]
  rcases (hx i).eq_or_lt with h | h
  · simp [← h]
  · have hp : 0 < f (slack A b x i) :=
      hs _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),h⟩)
    have hp' : (0:ℝ) < f (slack A b x i) := by exact_mod_cast hp
    exact ⟨hp'.le, iff_of_false hp'.ne' h.ne'⟩

private theorem finite_step {K : Type*} (S : Finset K) (f : K → ℝ)
    (pos : ∀ i ∈ S, 0 < f i) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, t ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨t,ht,h⟩ := ih (fun j hj => pos j (mem_insert_of_mem hj))
    refine ⟨min (f i) t, lt_min (pos i (mem_insert_self ..)) ht, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact min_le_left ..
    · exact (min_le_right ..).trans (h j hj)

private theorem linear_extrapolation (w x y : J → ℝ) (t : ℝ) :
    (∑ j, w j * (x j + t*(x j-y j))) =
      (∑ j, w j*x j) + t*((∑ j, w j*x j) - (∑ j, w j*y j)) := by
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Any attained minimum of a linear functional on a rational polyhedron
has a rational minimizing point. The objective itself may even be real.
The proof preserves the active face and extends the line from the rational
point a positive distance beyond the original optimum. -/
theorem rational_minimizer (A : I → J → ℚ) (b : I → ℚ) (x w : J → ℝ)
    (hx : ∀ i, 0 ≤ slack A b x i)
    (hmin : ∀ z : J → ℝ, (∀ i, 0 ≤ slack A b z i) →
        (∑ j, w j*x j) ≤ ∑ j, w j*z j) :
    ∃ y : J → ℚ, (∀ i, 0 ≤ slack A b (fun j => (y j : ℝ)) i) ∧
      (∑ j, w j*(y j : ℝ)) = ∑ j, w j*x j := by
  classical
  obtain ⟨y,hy⟩ := rational_same_face A b x hx
  let z (j : J) : ℝ := y j
  let g := slack A b x
  let h := slack A b z
  let bad := univ.filter (fun i => g i < h i)
  have hs (i) (hi : i ∈ bad) : 0 < g i := by
    have ha := (mem_filter.mp hi).2
    by_contra! hle
    have ee : g i = 0 := le_antisymm hle (hx i)
    have ez : h i = 0 := (hy i).2.mpr ee
    linarith
  obtain ⟨t,ht,htb⟩ := finite_step bad (fun i => g i/(h i - g i))
    (fun i hi => div_pos (hs i hi) (sub_pos.mpr (mem_filter.mp hi).2))
  let next (j : J) := x j + t*(x j-z j)
  have hh (i) : 0 ≤ slack A b next i := by
    have exp : slack A b next i = g i + t*(g i-h i) := by
      unfold g h slack next
      rw [linear_extrapolation]
      ring
    rw [exp]
    by_cases hi : i ∈ bad
    · have := (le_div_iff₀ (sub_pos.mpr (mem_filter.mp hi).2)).mp (htb i hi)
      linarith only [this]
    · have diff : h i ≤ g i := by simpa [bad] using hi
      exact add_nonneg (hx i) (mul_nonneg ht.le (sub_nonneg.mpr diff))
  have bb := hmin next hh
  rw [show (∑ j, w j * next j) = _ from linear_extrapolation w x z t] at bb
  have ee : (∑ j, w j*z j) ≤ ∑ j, w j*x j := by
    by_contra! le
    linarith [mul_neg_of_pos_of_neg ht (sub_neg.mpr le)]
  exact ⟨y, fun i => (hy i).1, le_antisymm ee (hmin z (fun i => (hy i).1))⟩

#print axioms rational_same_face
#print axioms rational_minimizer

end Paper01.RationalLP




