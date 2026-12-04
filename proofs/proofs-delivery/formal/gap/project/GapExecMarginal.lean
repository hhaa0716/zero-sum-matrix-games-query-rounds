import SamplingHit
import FiniteImageLaw
import Mathlib.Tactic

/-! Projecting a flattened with-replacement sample onto any predetermined
list of distinct positions recovers the iid sample law at that layer. -/
namespace Paper01.GapExecMarginal
open Finset SamplingHit
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {k l : ℕ}

theorem fiber (p : I → ℝ) (hp : ∑ i, p i = 1) (e : Fin k ↪ Fin l) (v : Fin k → I) :
    Upper.FiniteImageLaw.mass (drawWeight p) (fun w : Fin l → I => fun i => w (e i)) v =
      drawWeight p v := by
  let ok (j : Fin l) (a : I) := ∀ i, e i = j → a = v i
  let f (j : Fin l) (a : I) := if ok j a then p a else 0
  have factor (w : Fin l → I) :
      (if (fun i => w (e i)) = v then drawWeight p w else 0) = ∏ j, f j (w j) := by
    by_cases h : (fun i => w (e i)) = v
    · rw [if_pos h]
      exact prod_congr rfl fun j _ => (if_pos (fun i hij => hij ▸ congrFun h i)).symm
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [if_neg h]
      symm
      apply prod_eq_zero (mem_univ (e i))
      exact if_neg (fun h => hi (h i rfl))
  have at_image (i : Fin k) : ∑ a, f (e i) a = p (v i) := by
    have cond (a : I) : ok (e i) a ↔ a = v i :=
      ⟨fun h => h i rfl,fun h j hj => by simpa only [e.injective hj] using h⟩
    simp only [f,cond]
    simp
  let image := univ.image e
  have outside (j : Fin l) (hj : j ∉ image) : ∑ a, f j a = 1 := by
    have h (a : I) : ok j a := fun i hi => (hj (mem_image.mpr ⟨i,mem_univ i,hi⟩)).elim
    simpa [f,h] using hp
  unfold Upper.FiniteImageLaw.mass
  calc
    _ = ∑ w : Fin l → I, ∏ j, f j (w j) := by
      apply sum_congr rfl
      intro w _
      by_cases h : (fun i => w (e i)) = v <;> simpa [h] using factor w
    _ = ∏ j, ∑ a, f j a := (Fintype.prod_sum f).symm
    _ = ∏ j ∈ image, ∑ a, f j a := (prod_subset (subset_univ image)
      (fun j _ hj => outside j hj)).symm
    _ = _ := by rw [show image = univ.image e from rfl, prod_image e.injective.injOn]
                exact prod_congr rfl (fun i _ => at_image i)

theorem subtuple (p : I → ℝ) (hp : ∑ i, p i = 1) (e : Fin k ↪ Fin l)
    (F : (Fin k → I) → ℝ) :
    (∑ w : Fin l → I, drawWeight p w * F (fun a => w (e a))) =
      ∑ v : Fin k → I, drawWeight p v * F v := by
  rw [← Upper.FiniteImageLaw.transport (drawWeight p) (fun w : Fin l → I => fun i => w (e i)) F]
  simp only [fiber p hp e]

#print axioms subtuple
end
end Paper01.GapExecMarginal
