import SeededStages
import CachedCompiler
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability of the addresses actually examined by a seeded decision
tree and of its exact cached query count. -/
namespace Paper01.Upper.ZeroPublicMeas
open MeasureTheory Set CausalCompiler
open scoped Classical
noncomputable section

variable {Ω Z X Cell Entry : Type} [MeasurableSpace Ω] [MeasurableSpace Z]

/-- A finite-valued observed state chooses the measurable test applied to an
independent new tape. No sigma-algebra on the state representation is needed. -/
theorem joint_event (state : Ω → X) (hs : (range state).Finite)
    (hm : ∀ x, MeasurableSet {w | state w = x}) (event : X → Z → Prop)
    (he : ∀ x, MeasurableSet {z | event x z}) :
    MeasurableSet {p : Ω × Z | event (state p.1) p.2} := by
  let R := range state
  let _ : Fintype R := hs.fintype
  have eq : {p : Ω × Z | event (state p.1) p.2} =
      ⋃ x : R, {w | state w = x.val} ×ˢ {z | event x.val z} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_prod]
    exact ⟨fun h => ⟨⟨_,⟨p.1,rfl⟩⟩,rfl,h⟩,fun ⟨x,h₁,h₂⟩ => h₁ ▸ h₂⟩
  rw [eq]
  exact MeasurableSet.iUnion fun x => (hm x.val).prod (he x.val)

theorem plan_event {S : ℕ → Type} [∀ j, Fintype (S j)]
    (P : ℕ → X → Z → Plans Cell Entry) (L : ℕ → ℕ)
    (draw : Board Cell Entry → (j : ℕ) → X → Z → S j)
    (step : Board Cell Entry → (j : ℕ) → X → S j → X)
    (A : Board Cell Entry)
    (measP : ∀ j x t (B : List Cell → Prop), MeasurableSet {z | B (P j x z A t)})
    (atom : ∀ j x a, MeasurableSet {z | draw A j x z = a})
    (k i : ℕ) (x : X) (t : ℕ) (B : List Cell → Prop) :
    MeasurableSet {w : Fin k → Z | B (SeededStages.plan P L draw step k i x w A t)} := by
  induction k generalizing i x t with
  | zero => by_cases h : B [] <;> simp [SeededStages.plan,h]
  | succ k ih =>
    have front : Measurable (fun w : Fin (k+1) → Z => w 0) := measurable_pi_apply _
    have tail : Measurable (fun (w : Fin (k+1) → Z) (j : Fin k) => w j.succ) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply j.succ)
    by_cases h : t < L i
    · simpa only [SeededStages.plan,appendPlan,if_pos h,Set.preimage_ofPred_eq] using
        front (measP i x t B)
    · let F (a : S i) := {w : Fin (k+1) → Z | draw A i x (w 0) = a} ∩
          {w | B (SeededStages.plan P L draw step k (i+1) (step A i x a) (fun j => w j.succ) A (t-L i))}
      have eq : {w : Fin (k+1) → Z | B (SeededStages.plan P L draw step (k+1) i x w A t)} = ⋃ a, F a := by
        ext w
        simp only [SeededStages.plan,appendPlan,if_neg h,Set.mem_ofPred_eq,Set.mem_iUnion,F,Set.mem_inter_iff]
        exact ⟨fun hw => ⟨_,rfl,hw⟩,fun ⟨a,ha,hw⟩ => ha ▸ hw⟩
      rw [eq]
      apply MeasurableSet.iUnion
      intro a
      exact (front (atom i x a)).inter (tail (ih (i+1) (step A i x a) (t-L i)))

/-- Counting distinct entries uses the same actual selected addresses. -/
theorem seen_measurable [Fintype Cell] [DecidableEq Cell] (P : Ω → Plans Cell Entry)
    (A : Board Cell Entry) (T : ℕ)
    (coords : ∀ t < T, ∀ B : List Cell → Prop, MeasurableSet {w | B (P w A t)}) :
    Measurable (fun w => (CachedCompiler.seen (P w) A T).card) := by
  let visited (w : Ω) (p : Cell) := ∃ t ∈ Finset.range T, p ∈ P w A t
  have one (p : Cell) : MeasurableSet {w | visited w p} := by
    have eq : {w | visited w p} = ⋃ t : Fin T, {w | p ∈ P w A t.val} := by
      ext w
      simp only [visited,Finset.mem_range,Set.mem_iUnion,Set.mem_ofPred_eq]
      exact ⟨fun ⟨t,ht,hp⟩ => ⟨⟨t,ht⟩,hp⟩,fun ⟨t,hp⟩ => ⟨t.val,t.isLt,hp⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun t => coords t t.isLt _
  have eq : (fun w => (CachedCompiler.seen (P w) A T).card) =
      fun w => ∑ p : Cell, if visited w p then (1:ℕ) else 0 := by
    funext w
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext p
    simp [CachedCompiler.mem_seen,visited]
  rw [eq]
  exact Finset.measurable_fun_sum _ (fun p _ => Measurable.ite (one p) measurable_const measurable_const)

#print axioms joint_event
#print axioms plan_event
#print axioms seen_measurable
end
end Paper01.Upper.ZeroPublicMeas
