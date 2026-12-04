import NearUnion
import Mathlib.Data.Fintype.BigOperators

/-! Charge only the selected addresses in each visible prefix. Averaging
over a second, independent experiment can make this cost far smaller than
the worst-case total number of entries. -/
namespace Paper01.FullAdaptiveUnion
open Finset
open scoped Classical
noncomputable section

theorem adaptive_union {W T K C : Type*} [Fintype W] [Fintype T]
    (key : T → W → K) (batch : T → W → Finset C) (hit : T → W → C → Prop)
    (p : ℝ)
    (visible : ∀ t u v, key t u = key t v → batch t u = batch t v)
    (cell : ∀ t u x, x ∈ batch t u →
      ((univ.filter fun w => key t w = key t u ∧ hit t w x).card : ℝ) ≤
        (univ.filter (fun w => key t w = key t u)).card * p) :
    ((univ.filter (fun w => ∃ t, ∃ x ∈ batch t w, hit t w x)).card : ℝ) ≤
      (∑ w, ∑ t, ((batch t w).card : ℝ)) * p := by
  classical
  let bad (t : T) := univ.filter (fun w => ∃ x ∈ batch t w, hit t w x)
  have one (t : T) (u : W) :
      (((bad t).filter (fun w => key t w = key t u)).card : ℝ) ≤
        ∑ w ∈ univ.filter (fun w => key t w = key t u), ((batch t w).card : ℝ) * p := by
    let F := univ.filter (fun w => key t w = key t u)
    let H (x : C) := univ.filter (fun w => key t w = key t u ∧ hit t w x)
    have sub : (bad t).filter (fun w => key t w = key t u) ⊆ (batch t u).biUnion H := by
      intro w hw
      obtain ⟨hw',he⟩ := mem_filter.mp hw
      obtain ⟨x,hx,hh⟩ : ∃ x ∈ batch t w, hit t w x := (mem_filter.mp hw').2
      rw [visible t w u he] at hx
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,he,hh⟩⟩
    have count := (card_le_card sub).trans card_biUnion_le
    calc
      _ ≤ ∑ x ∈ batch t u, ((H x).card : ℝ) := by exact_mod_cast count
      _ ≤ ∑ _x ∈ batch t u, (F.card : ℝ)*p := sum_le_sum (cell t u)
      _ = ∑ _w ∈ F, ((batch t u).card : ℝ)*p := by simp; ring
      _ = _ := by
        apply sum_congr rfl
        intro w hw
        rw [visible t w u (mem_filter.mp hw).2]
  have roundCost (t : T) : ((bad t).card : ℝ) ≤ ∑ w, ((batch t w).card : ℝ)*p := by
    let keys := univ.image (key t)
    have maps (w : W) : key t w ∈ keys := mem_image.mpr ⟨w,mem_univ _,rfl⟩
    have part := card_eq_sum_card_fiberwise (s := bad t) (t := keys) (f := key t) (fun w _ => maps w)
    calc
      _ = ∑ q ∈ keys, (((bad t).filter fun w => key t w = q).card : ℝ) := by exact_mod_cast part
      _ ≤ ∑ q ∈ keys, ∑ w ∈ univ.filter (fun w => key t w = q), ((batch t w).card : ℝ)*p := by
        apply sum_le_sum
        intro q hq
        obtain ⟨u,_,rfl⟩ := mem_image.mp hq
        exact one t u
      _ = _ := sum_fiberwise_of_maps_to (fun w _ => maps w) _
  have sub : (univ.filter (fun w => ∃ t, ∃ x ∈ batch t w, hit t w x)) ⊆ univ.biUnion bad := by
    intro w hw
    obtain ⟨t,ht⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have count := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ t, ((bad t).card : ℝ) := by exact_mod_cast count
    _ ≤ ∑ t, ∑ w, ((batch t w).card : ℝ)*p := sum_le_sum (fun t _ => roundCost t)
    _ = _ := by rw [sum_comm]; simp only [sum_mul]

/-- Condition on the grid for the geometric collision estimate, swap the
two finite sums, then charge the fresh marked cells over grids separately
for each geometric world. -/
theorem product_charge {W Z T K C : Type*} [Fintype W] [Fintype Z] [Fintype T]
    (key : T → W → K) (batch : Z → T → W → Finset C) (hit : T → W → C → Prop)
    (p b : ℝ) (hp : 0 ≤ p)
    (visible : ∀ z t u v, key t u = key t v → batch z t u = batch z t v)
    (cell : ∀ z t u x, x ∈ batch z t u →
      ((univ.filter fun w => key t w = key t u ∧ hit t w x).card : ℝ) ≤
        (univ.filter (fun w => key t w = key t u)).card * p)
    (charged : ∀ w, (∑ z, ∑ t, ((batch z t w).card : ℝ)) ≤ Fintype.card Z*b) :
    ((univ.filter (fun wz : W × Z => ∃ t, ∃ x ∈ batch wz.2 t wz.1, hit t wz.1 x)).card : ℝ) ≤
      Fintype.card (W × Z) * (b*p) := by
  classical
  let E (w : W) (z : Z) := ∃ t, ∃ x ∈ batch z t w, hit t w x
  have split : (univ.filter (fun wz : W × Z => E wz.1 wz.2)).card =
      ∑ z, (univ.filter (fun w => E w z)).card := by
    simp only [card_filter, Fintype.sum_prod_type]
    rw [sum_comm]
  calc
    _ = ∑ z, ((univ.filter (fun w => E w z)).card : ℝ) := by exact_mod_cast split
    _ ≤ ∑ z, (∑ w, ∑ t, ((batch z t w).card : ℝ))*p :=
      sum_le_sum (fun z _ => adaptive_union key (batch z) hit p (visible z) (cell z))
    _ = (∑ w, ∑ z, ∑ t, ((batch z t w).card : ℝ))*p := by
      rw [← sum_mul, sum_comm (f:=fun z w => ∑ t, ((batch z t w).card : ℝ))]
    _ ≤ (∑ _w : W, (Fintype.card Z : ℝ)*b)*p :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun w _ => charged w) hp
    _ = _ := by simp [Fintype.card_prod]; ring

#print axioms adaptive_union
#print axioms product_charge
end
end Paper01.FullAdaptiveUnion
