import SparseMass
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FunProp

/-! Concrete minimization and deletion in the sparse algorithm.
The row type may include the virtual row as one of its indices. -/

namespace Paper01.SparseMass

open Finset
variable {I H : Type*} [Fintype I]

def rowPayoff (A : H → I → ℝ) (i : H) (z : I → ℝ) : ℝ := ∑ j, A i j*z j

def feasible (A : H → I → ℝ) (v : ℝ) (S : Set H) : Set (I → ℝ) :=
  stdSimplex ℝ I ∩ {z | ∀ i ∈ S, rowPayoff A i z ≤ v}

theorem feasible_antitone (A : H → I → ℝ) (v : ℝ) : Antitone (feasible A v) := by
  intro S S' hs z hz
  exact ⟨hz.1, fun i hi => hz.2 i (hs hi)⟩

theorem feasible_convex (A : H → I → ℝ) (v : ℝ) (S : Set H) :
    Convex ℝ (feasible A v S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ I hx.1 hy.1 ha hb hab, ?_⟩
  intro i hi
  have expand : rowPayoff A i (a • x + b • y) = a * rowPayoff A i x + b * rowPayoff A i y := by
    unfold rowPayoff
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  rw [expand]
  calc
    _ ≤ a*v + b*v := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i hi) ha)
      (mul_le_mul_of_nonneg_left (hy.2 i hi) hb)
    _ = v := by rw [← add_mul, hab, one_mul]

theorem feasible_compact (A : H → I → ℝ) (v : ℝ) (S : Set H) :
    IsCompact (feasible A v S) := by
  have closed : IsClosed {z | ∀ i ∈ S, rowPayoff A i z ≤ v} := by
    have eq : {z | ∀ i ∈ S, rowPayoff A i z ≤ v} =
        ⋂ i ∈ S, {z | rowPayoff A i z ≤ v} := by ext; simp
    rw [eq]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    unfold rowPayoff
    fun_prop
  exact (isCompact_stdSimplex ℝ I).inter_right closed

variable [DecidableEq I]

/-- Existence and mass comparison for the actual finite matrix constraints. -/
theorem exists_sparse_center (A : H → I → ℝ) (v : ℝ) (S : Set H) (F : Finset I) (τ : ℝ)
    (hne : (feasible A v S).Nonempty) :
    ∃ y ∈ feasible A v S, (∀ z ∈ feasible A v S, objective F τ y ≤ objective F τ z) ∧
      ∀ z ∈ feasible A v S, charge F τ y ≤ ∑ j ∈ removed F τ y, z j := by
  have hcontinuous : Continuous (objective F τ) := by unfold objective; fun_prop
  obtain ⟨y, hy, hmin⟩ := (feasible_compact A v S).exists_isMinOn hne hcontinuous.continuousOn
  refine ⟨y, hy, hmin, fun z hz => ?_⟩
  exact charge_le_removed (feasible_convex A v S) hy hz
    (fun j _ => mem_Icc_of_mem_stdSimplex hy.1 j)
    (fun j _ => mem_Icc_of_mem_stdSimplex hz.1 j) hmin

variable {J : Type*} [DecidableEq J]

/-- Remaining columns before round t. The recursion depends only on earlier choices. -/
noncomputable def remaining (initial : Finset J) (τ : ℝ) (y : ℕ → J → ℝ) : ℕ → Finset J
  | 0 => initial
  | t+1 => remaining initial τ y t \ removed (remaining initial τ y t) τ (y t)

theorem remaining_antitone (initial : Finset J) (τ : ℝ) (y : ℕ → J → ℝ) :
    Antitone (remaining initial τ y) :=
  antitone_nat_of_succ_le fun _ => Finset.sdiff_subset

theorem removed_disjoint {a b : ℕ} (initial : Finset J) (τ : ℝ) (y : ℕ → J → ℝ)
    (hab : a < b) :
    Disjoint (removed (remaining initial τ y a) τ (y a)) (removed (remaining initial τ y b) τ (y b)) := by
  refine Finset.disjoint_left.mpr fun j hj hj' => ?_
  have later : j ∈ remaining initial τ y b := (Finset.mem_filter.mp hj').1
  have next : j ∈ remaining initial τ y (a+1) := remaining_antitone initial τ y hab later
  exact (Finset.mem_sdiff.mp next).2 hj

/-- A feasible sparse trace cannot spend more than one unit of mass.
Rows may be added arbitrarily as long as the active set grows. The
comparator is constructed from the last feasible round. -/
theorem trace_charge_le_one (A : H → I → ℝ) (v τ : ℝ) (initial : Finset I)
    (T : ℕ) (S : ℕ → Set H) (hS : Monotone S) (y : ℕ → I → ℝ)
    (hy : ∀ t ≤ T, y t ∈ feasible A v (S t))
    (hmin : ∀ t ≤ T, ∀ z ∈ feasible A v (S t),
      objective (remaining initial τ y t) τ (y t) ≤ objective (remaining initial τ y t) τ z) :
    ∑ t : Fin (T+1), charge (remaining initial τ y t.val) τ (y t.val) ≤ 1 := by
  apply total_charge_le_one (F := fun t : Fin (T+1) => remaining initial τ y t.val)
    (K := fun t => feasible A v (S t.val)) (y := fun t => y t.val) (z := y T)
  · exact fun t => feasible_convex A v (S t.val)
  · exact fun t => hy t.val (by omega)
  · exact fun t => feasible_antitone A v (hS (show t.val ≤ T by omega)) (hy T le_rfl)
  · exact fun t j => mem_Icc_of_mem_stdSimplex (hy t.val (by omega)).1 j
  · exact fun j => mem_Icc_of_mem_stdSimplex (hy T le_rfl).1 j
  · exact (hy T le_rfl).1.2
  · exact fun t => hmin t.val (by omega)
  · intro a _ b _ hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact removed_disjoint initial τ y hab
    · exact (removed_disjoint initial τ y hba).symm

#print axioms exists_sparse_center
#print axioms trace_charge_le_one
end Paper01.SparseMass
