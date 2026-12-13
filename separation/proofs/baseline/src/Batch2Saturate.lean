import Batch2Online
import Mathlib.Analysis.Convex.KreinMilman

namespace Batch2.Lower
open Finset Set Filter Topology
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem saturate (W : I → J → ℝ) :
    ∃ z : I → ℝ, (∀ i, |z i| ≤ 1) ∧ (∀ j, ∑ i, z i * W i j = 0) ∧
      (Finset.univ.filter (fun i => |z i| < 1)).card ≤ Fintype.card J := by
  let C := Set.Icc (-1 : I → ℝ) 1 ∩ {z | ∑ i, z i • W i = 0}
  have cp : IsCompact C := isCompact_Icc.inter_right
    (isClosed_eq (by fun_prop : Continuous (fun z : I → ℝ => ∑ i, z i • W i)) continuous_const)
  have ne : C.Nonempty := ⟨0,⟨fun _ => by simp,fun _ => by simp⟩,by simp⟩
  obtain ⟨z,hz⟩ := cp.extremePoints_nonempty ne
  obtain ⟨⟨b,g⟩,ext⟩ := mem_extremePoints_iff_left.mp hz
  have bound (i : I) : |z i| ≤ 1 := abs_le.mpr ⟨b.1 i,b.2 i⟩
  change ∑ i, z i • W i = 0 at g
  refine ⟨z,bound,fun j => ?_,?_⟩
  · simpa [Finset.sum_apply] using congrFun g j
  let S := Finset.univ.filter (fun i => |z i| < 1)
  have lin : LinearIndependent ℝ (fun i : S => W i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro u hu i
    let v := fun j : I => if h : j ∈ S then u ⟨j,h⟩ else 0
    have ev (j : S) : v j.val = u j := dif_pos j.property
    have ker : ∑ j, v j • W j = 0 := by
      rw [← Finset.sum_subset (subset_univ S) (by
        intro j _ hj;simp only [v,dif_neg hj,zero_smul])]
      rw [← Finset.sum_attach]
      simpa only [ev,Finset.attach_eq_univ] using hu
    have box : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), ∀ j, |z j| + |a*v j| ≤ 1 := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j ∈ S
      · have lt : |z j| < 1 := (mem_filter.mp hj).2
        have ct : Continuous (fun a : ℝ => |z j| + |a*v j|) := by fun_prop
        exact ((ct.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually
          (ge_mem_nhds (show |z j|+|0*v j| < 1 by simpa)))
      · exact Eventually.of_forall (fun a => by simpa [v,hj] using bound j)
    obtain ⟨a,ba,pa⟩ := (box.and self_mem_nhdsWithin).exists
    have pos : 0 < a := pa
    have pert (d : ℝ) (e : |d| = |a|) : z + d • v ∈ C := by
      have le (j : I) : |z j + d*v j| ≤ 1 := by
        apply (abs_add_le _ _).trans
        rw [abs_mul,e,← abs_mul]
        exact ba j
      refine ⟨⟨fun j => (abs_le.mp (le j)).1,fun j => (abs_le.mp (le j)).2⟩,?_⟩
      change ∑ j, (z + d • v) j • W j = 0
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
        sum_add_distrib,← Finset.smul_sum,ker,g,smul_zero,add_zero]
    have seg : z ∈ openSegment ℝ (z + a • v) (z + (-a) • v) := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have same := congrFun (ext _ (pert a rfl) _ (pert (-a) (abs_neg a)) seg) i.val
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ev,add_eq_left,mul_eq_zero] at same
    exact same.resolve_left pos.ne'
  simpa only [Fintype.card_coe,Module.finrank_pi] using lin.fintype_card_le_finrank

#print axioms saturate
end
end Batch2.Lower

