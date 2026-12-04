import Mathlib.Tactic

/-! Disjoint shells of actual sampled label pools. A label appearing more
than once is assigned to its first pool. Labels never drawn form the exterior. -/
namespace Paper01.GapTierPartition
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}

def candidates (S : Fin D → Finset J) (j : J) := univ.filter (fun i => j ∈ S i)

def block (S : Fin D → Finset J) (j : J) : Option (Fin D) :=
  if h : (candidates S j).Nonempty then some ((candidates S j).min' h) else none

def «prefix» (S : Fin D → Finset J) (d : ℕ) := (univ.filter (fun i : Fin D => (i:ℕ)<d)).biUnion S

omit [Fintype J] in
theorem first {S : Fin D → Finset J} {j : J} {i : Fin D} (h : block S j = some i) :
    j∈S i ∧ j∉«prefix» S i := by
  unfold block at h
  split at h
  · rename_i hne
    have eq' : (candidates S j).min' hne = i := Option.some.inj h
    have hmem := (candidates S j).min'_mem hne
    rw [eq'] at hmem
    change i ∈ univ.filter (fun t : Fin D => j ∈ S t) at hmem
    refine ⟨(mem_filter.mp hmem).2, ?_⟩
    intro hp
    obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hp
    have hh := (candidates S j).min'_le a (mem_filter.mpr ⟨mem_univ _,hj⟩)
    rw [eq'] at hh
    exact (not_lt_of_ge hh) (mem_filter.mp ha).2
  · contradiction

omit [Fintype J] in
theorem exterior {S : Fin D → Finset J} {j : J} (h : block S j = none) : j ∉ «prefix» S D := by
  unfold block at h
  split at h
  · contradiction
  · rename_i hfalse
    intro hp
    obtain ⟨i,_,hj⟩ := mem_biUnion.mp hp
    exact hfalse ⟨i, mem_filter.mpr ⟨mem_univ _,hj⟩⟩

def level : Option (Fin D) → ℕ
  | some i => (i:ℕ)
  | none => D

theorem local_mass (S : Fin D → Finset J) (u : J → ℝ) (hu : ∀ j, 0≤u j)
    (b : ℕ → ℝ) (bounds : ∀ d ≤ D, (∑ j : J with j ∉ «prefix» S d, u j) ≤ b d)
    (i : Option (Fin D)) : (∑ j : J with block S j = i, u j) ≤ b (level i) := by
  apply le_trans _ (bounds _ (by cases i with | none => rfl | some i => exact i.isLt.le))
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hu j)
  intro j hj
  obtain ⟨hu',eq⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hu',?_⟩
  cases i with
  | none => exact exterior eq
  | some i => exact (first eq).2

theorem fiber_size (S : Fin D → Finset J) (i : Fin D) :
    Fintype.card {j // block S j = some i} ≤ (S i).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (fun j : {j // block S j = some i} => (⟨j.1,(first j.2).1⟩ : ↥(S i)))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(S i) => z.val) h))

theorem outside_size (S : Fin D → Finset J) :
    Fintype.card {j // block S j = none} ≤ Fintype.card J :=
  Fintype.card_le_of_injective _ Subtype.val_injective

private theorem width_mono {a b : ℕ} (h : a≤b) :
    Real.sqrt (Real.log (2*(a:ℝ))) ≤ Real.sqrt (Real.log (2*(b:ℝ))) := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simpa only [Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero] using (Real.sqrt_nonneg (Real.log (2*(b:ℝ))))
  · apply Real.sqrt_le_sqrt
    apply Real.log_le_log (by positivity); exact_mod_cast (Nat.mul_le_mul_left 2 h)

/-- This upper bound ignores duplicate labels within a pool as well as any
overlap between different pools; neither can increase the shell width. -/
theorem effective_width (S : Fin D → Finset J) (b : ℕ → ℝ)
    (hb : ∀ i, 0≤b i) (sizes : Fin D → ℕ) (hsize : ∀ i, (S i).card ≤ sizes i) :
    (∑ i : Option (Fin D), b (level i) * Real.sqrt (Real.log (2*(Fintype.card {j // block S j = i}:ℝ)))) + Real.sqrt (Real.log 2) ≤
      (∑ i : Fin D, b i * Real.sqrt (Real.log (2*(sizes i:ℝ)))) +
        b D * Real.sqrt (Real.log (2*(Fintype.card J:ℝ))) + Real.sqrt (Real.log 2) := by
  rw [Fintype.sum_option]
  apply add_le_add_left
  rw [add_comm]
  exact add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (width_mono ((fiber_size S i).trans (hsize i))) (hb _))
    (mul_le_mul_of_nonneg_left (width_mono (outside_size S)) (hb _))

omit [Fintype J] in
/-- Construct each pool from its sampling tape without assuming distinct
draws in that tape. -/
theorem draw_card (sizes : Fin D → ℕ) (z : (i : Fin D) → Fin (sizes i) → J)
    (i : Fin D) : (univ.image (z i)).card ≤ sizes i := by
  simpa using (card_image_le (f:=z i) (s:=univ))

#print axioms local_mass
#print axioms effective_width
#print axioms draw_card
end
end Paper01.GapTierPartition
