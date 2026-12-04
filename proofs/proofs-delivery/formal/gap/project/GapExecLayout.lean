import GapExecSolver
import GapTierPartition
import Mathlib.Data.Fintype.EquivFin

/-! Canonical assignment of the supplementary iid coordinates to layers,
without padding short layers or identifying repeated outcomes. -/
namespace Paper01.GapExecLayout
open Finset
noncomputable section
variable {H d n : ℕ}

def total (D : Fin H → ℕ) := ∑ i, D i

def encoding (D : Fin H → ℕ) : (Σ i, Fin (D i)) ≃ Fin (total D) :=
  Fintype.equivFinOfCardEq (by simp [total,Fintype.card_sigma])

def slot (D : Fin H → ℕ) (i : Fin H) : Fin (D i) ↪ Fin (total D) where
  toFun := fun a => encoding D ⟨i,a⟩
  inj' := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp ((encoding D).injective h)).2

def tier (D : Fin H → ℕ) (j : Fin (total D)) := ((encoding D).symm j).1

theorem tier_slot (D : Fin H → ℕ) (i : Fin H) (a : Fin (D i)) : tier D (slot D i a) = i := by
  exact congrArg Sigma.fst ((encoding D).symm_apply_apply ⟨i,a⟩)

theorem slot_hits (D : Fin H → ℕ) (i : Fin H) (j : Fin (total D)) (h : tier D j = i) :
    ∃ a, slot D i a = j := by
  subst i
  exact ⟨((encoding D).symm j).2,(encoding D).apply_symm_apply j⟩

def layerSet (D : Fin H → ℕ) (w : Fin (total D) → Fin n) (i : Fin H) : Set (Fin n) :=
  Set.range (fun a => w (slot D i a))

theorem layer_subset (D : Fin H → ℕ) (s : Fin d → Fin n) (w : Fin (total D) → Fin n)
    (i : Fin H) : layerSet D w i ⊆ GapExecSolver.cumulative (tier D) s w i.succ := by
  rintro _ ⟨a,rfl⟩
  exact Or.inr ⟨_,by rw [tier_slot]; exact Nat.lt_succ_self _,rfl⟩

theorem cumulative_succ (D : Fin H → ℕ) (s : Fin d → Fin n) (w : Fin (total D) → Fin n)
    (i : Fin H) :
    GapExecSolver.cumulative (tier D) s w i.succ =
      GapExecSolver.cumulative (tier D) s w i.castSucc ∪ layerSet D w i := by
  ext j
  constructor
  · rintro (hs | ⟨j',hj,heq⟩)
    · exact Or.inl (Or.inl hs)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
      · exact Or.inl (Or.inr ⟨j',lt,heq⟩)
      · obtain ⟨a,ha⟩ := slot_hits D i j' (Fin.ext eq)
        exact Or.inr ⟨a,(congrArg w ha).trans heq⟩
  · rintro (h | h)
    · exact GapExecSolver.prefix_mono _ _ _ (by exact Nat.le_succ i.val) h
    · exact layer_subset D s w i h

def actualSet (D : Fin H → ℕ) (s : Fin d → Fin n) (w : Fin (total D) → Fin n) :
    Fin (H+1) → Finset (Fin n) :=
  Fin.cases (univ.image s) (fun i => univ.image (fun a => w (slot D i a)))

/-- The statistical shell partition and the constraints used by the paid
solver have literally the same cumulative population of action labels. -/
theorem partition_prefix (D : Fin H → ℕ) (s : Fin d → Fin n) (w : Fin (total D) → Fin n)
    (j : Fin (H+1)) :
    (GapTierPartition.prefix (actualSet D s w) (j.val+1) : Set (Fin n)) =
      GapExecSolver.cumulative (tier D) s w j := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,hm⟩ := mem_biUnion.mp hv
    have lt : a.val < j.val+1 := (mem_filter.mp ha).2
    revert lt hm
    refine Fin.cases ?_ (fun i => ?_) a
    · intro hm _
      change v ∈ univ.image s at hm
      obtain ⟨q,_,hq⟩ := mem_image.mp hm
      exact Or.inl ⟨q,hq⟩
    · intro hm lt
      change v ∈ univ.image (fun a => w (slot D i a)) at hm
      obtain ⟨q,_,hq⟩ := mem_image.mp hm
      refine Or.inr ⟨slot D i q,?_,hq⟩
      rw [tier_slot]
      exact Nat.lt_of_succ_lt_succ lt
  · rintro (⟨a,ha⟩ | ⟨p,hp,hv⟩)
    · exact mem_biUnion.mpr ⟨0,mem_filter.mpr ⟨mem_univ _, Nat.succ_pos _⟩,
        mem_image.mpr ⟨a,mem_univ _,ha⟩⟩
    · let i := tier D p
      obtain ⟨a,ha⟩ := slot_hits D i p rfl
      refine mem_biUnion.mpr ⟨i.succ,mem_filter.mpr ⟨mem_univ _,Nat.succ_lt_succ hp⟩,?_⟩
      exact mem_image.mpr ⟨a,mem_univ _,(congrArg w ha).trans hv⟩

#print axioms cumulative_succ
#print axioms partition_prefix
end
end Paper01.GapExecLayout
