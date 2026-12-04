import ZeroPublicMeas

/-! Measurability of the number of distinct cells paid for by an adaptive
protocol. Membership need only be measurable separately for each address. -/
namespace Paper01.FrontCellMeasure

open Finset MeasureTheory
open scoped Classical

variable {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C]

theorem card_union (F : ℕ → Ω → Finset C) (B : ℕ)
    (hit : ∀ t<B, ∀ c, MeasurableSet {z | c ∈ F t z}) :
    Measurable (fun z => ((range B).biUnion (fun t => F t z)).card) := by
  let visited (z : Ω) (c : C) := ∃ t < B, c ∈ F t z
  have one (c : C) : MeasurableSet {z | visited z c} := by
    have eq : {z | visited z c} = ⋃ t : Fin B, {z | c ∈ F t.val z} := by
      ext z
      simp only [visited,Set.mem_iUnion,Set.mem_ofPred_eq]
      exact ⟨fun ⟨t,h,hc⟩ => ⟨⟨t,h⟩,hc⟩, fun ⟨t,hc⟩ => ⟨t.val,t.isLt,hc⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun t => hit t t.isLt c
  have eq : (fun z => ((range B).biUnion (fun t => F t z)).card) =
      fun z => ∑ c : C, if visited z c then (1:ℕ) else 0 := by
    funext z
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext c
    simp [visited]
  rw [eq]
  exact Finset.measurable_fun_sum _ (fun c _ => Measurable.ite (one c) measurable_const measurable_const)

end Paper01.FrontCellMeasure
