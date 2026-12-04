import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Counting hits along a simulated adaptive trajectory. The address list
may depend on the round and its observed prefix. A bound on the total cost
of every trajectory is charged once after conditioning on those prefixes. -/
namespace Paper01.NearUnion

open Finset
open scoped Classical

theorem adaptive_union {Ω T P X : Type*} [Fintype Ω] [Fintype T]
    (key : T → Ω → P) (batch : T → Ω → List X) (hit : T → Ω → X → Prop)
    (p : ℝ) (B : ℕ) (hp : 0 ≤ p)
    (visible : ∀ t u v, key t u = key t v → batch t u = batch t v)
    (cell : ∀ t u x, x ∈ batch t u →
      ((univ.filter fun w => key t w = key t u ∧ hit t w x).card : ℝ) ≤
        (univ.filter (fun w => key t w = key t u)).card * p)
    (budget : ∀ w, ∑ t, (batch t w).length ≤ B) :
    ((univ.filter fun w => ∃ t, ∃ x ∈ batch t w, hit t w x).card : ℝ) ≤
      Fintype.card Ω * (B : ℝ) * p := by
  classical
  let bad (t : T) := univ.filter (fun w => ∃ x ∈ batch t w, hit t w x)
  have one (t : T) (u : Ω) :
      (((bad t).filter (fun w => key t w = key t u)).card : ℝ) ≤
        ∑ w ∈ univ.filter (fun w => key t w = key t u), ((batch t w).length : ℝ) * p := by
    let F := univ.filter (fun w => key t w = key t u)
    let Q := (batch t u).toFinset
    let H (x : X) := univ.filter (fun w => key t w = key t u ∧ hit t w x)
    have sub : (bad t).filter (fun w => key t w = key t u) ⊆ Q.biUnion H := by
      intro w hw
      obtain ⟨badW,hkey⟩ := mem_filter.mp hw
      obtain ⟨x,hx,hh⟩ : ∃ x ∈ batch t w, hit t w x := (mem_filter.mp badW).2
      rw [visible t w u hkey] at hx
      exact mem_biUnion.mpr ⟨x,List.mem_toFinset.mpr hx,mem_filter.mpr ⟨mem_univ _,hkey,hh⟩⟩
    have count : ((bad t).filter (fun w => key t w = key t u)).card ≤ ∑ x ∈ Q, (H x).card :=
      (card_le_card sub).trans card_biUnion_le
    calc
      _ ≤ ∑ x ∈ Q, ((H x).card : ℝ) := by exact_mod_cast count
      _ ≤ ∑ _x ∈ Q, (F.card : ℝ)*p :=
        sum_le_sum (fun x hx => cell t u x (List.mem_toFinset.mp hx))
      _ = Q.card * ((F.card : ℝ)*p) := by simp
      _ ≤ (batch t u).length * ((F.card : ℝ)*p) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le (batch t u))
          (mul_nonneg (Nat.cast_nonneg _) hp)
      _ = ∑ _w ∈ F, ((batch t u).length : ℝ)*p := by simp; ring
      _ = _ := by
        apply sum_congr rfl
        intro w hw
        rw [visible t w u (mem_filter.mp hw).2]
  have roundCost (t : T) : ((bad t).card : ℝ) ≤ ∑ w, ((batch t w).length : ℝ)*p := by
    let keys := univ.image (key t)
    have maps (w : Ω) : key t w ∈ keys := mem_image.mpr ⟨w,mem_univ _,rfl⟩
    have partition := card_eq_sum_card_fiberwise (s := bad t) (t := keys)
      (f := key t) (fun w _ => maps w)
    calc
      _ = ∑ q ∈ keys, (((bad t).filter fun w => key t w = q).card : ℝ) := by exact_mod_cast partition
      _ ≤ ∑ q ∈ keys, ∑ w ∈ univ.filter (fun w => key t w = q), ((batch t w).length : ℝ)*p := by
        apply sum_le_sum
        intro q hq
        obtain ⟨u,_,rfl⟩ := mem_image.mp hq
        exact one t u
      _ = _ := sum_fiberwise_of_maps_to (fun w _ => maps w) _
  have sub : (univ.filter fun w => ∃ t, ∃ x ∈ batch t w, hit t w x) ⊆ univ.biUnion bad := by
    intro w hw
    obtain ⟨t,ht⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have count := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ t, ((bad t).card : ℝ) := by exact_mod_cast count
    _ ≤ ∑ t, ∑ w, ((batch t w).length : ℝ)*p := sum_le_sum (fun t _ => roundCost t)
    _ = ∑ w, (∑ t, ((batch t w).length : ℝ))*p := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ _w : Ω, (B : ℝ)*p := sum_le_sum (fun w _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast budget w) hp)
    _ = _ := by simp [mul_assoc]

#print axioms adaptive_union
end Paper01.NearUnion
