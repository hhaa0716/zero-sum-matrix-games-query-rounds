import G7General
import Batch2FPBrouwer

/-! Existence for a fully read finite bimatrix. No minimax hypothesis on the two payoffs. -/
namespace Complexity
open Paper01 Paper01.Upper.IntervalSolver Batch2 Finset
open scoped Classical
noncomputable section

namespace GainFix
variable {n : ℕ}

def gain (p u : Fin n → ℝ) (i : Fin n) : ℝ := max (u i - E p u) 0
def update (p u : Fin n → ℝ) (i : Fin n) : ℝ :=
  (p i + gain p u i) / (1 + ∑ j, gain p u j)

theorem den_pos (p u : Fin n → ℝ) : 0 < 1 + ∑ j, gain p u j :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => le_max_right _ _)

theorem normalized (p u : Fin n → ℝ) (h : p ∈ stdSimplex ℝ (Fin n)) :
    update p u ∈ stdSimplex ℝ (Fin n) := by
  refine ⟨fun i => div_nonneg (add_nonneg (h.1 i) (le_max_right _ _)) (den_pos p u).le,?_⟩
  simp only [update,← sum_div,sum_add_distrib,h.2]
  exact div_self (den_pos p u).ne'

/-- At a fixed point the squared positive deviations sum to zero. -/
theorem no_gain (p u : Fin n → ℝ) (h : p ∈ stdSimplex ℝ (Fin n)) (fix : update p u = p) :
    ∀ i, u i ≤ E p u := by
  let S := ∑ j, gain p u j
  have eq (i : Fin n) : gain p u i = p i * S := by
    have k := (div_eq_iff (den_pos p u).ne').mp (congrFun fix i)
    change p i + gain p u i = p i * (1 + S) at k
    linarith
  have ident (i : Fin n) : (gain p u i)^2 = p i * u i * S - p i * (E p u * S) := by
    have step : (gain p u i)^2 = gain p u i * (u i - E p u) := by
      unfold gain
      rcases le_total (u i - E p u) 0 with le | ge
      · rw [max_eq_right le]; ring
      · rw [max_eq_left ge]; ring
    rw [step,eq i]
    ring
  have zero : ∑ i, (gain p u i)^2 = 0 := by
    simp only [ident,sum_sub_distrib,← sum_mul,h.2,one_mul,E]
    ring
  intro i
  by_contra! hi
  have pos : 0 < gain p u i := lt_of_lt_of_le (sub_pos.mpr hi) (le_max_left _ _)
  have bad : 0 < ∑ j, (gain p u j)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos pos⟩
  exact (ne_of_gt bad) zero

abbrev Profiles (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
def region (n : ℕ) : Set (Profiles n) := (stdSimplex ℝ (Fin n)) ×ˢ (stdSimplex ℝ (Fin n))
def row (A : Bi n) (x : Profiles n) (i : Fin n) : ℝ := E x.2 (fun j => ((A (i,j)).1:ℝ))
def col (A : Bi n) (x : Profiles n) (j : Fin n) : ℝ := E x.1 (fun i => ((A (i,j)).2:ℝ))
def step (A : Bi n) (x : Profiles n) : Profiles n :=
  (update x.1 (row A x),update x.2 (col A x))

theorem continuous_update {X : Type} [TopologicalSpace X] {p u : X → Fin n → ℝ}
    (hp : Continuous p) (hu : Continuous u) :
    Continuous (fun x => update (p x) (u x)) := by
  have c (i : Fin n) : Continuous (fun x => gain (p x) (u x) i) := by
    unfold gain E
    fun_prop
  apply continuous_pi
  intro i
  exact (((continuous_apply i).comp hp).add (c i)).div (continuous_const.add (continuous_finsetSum _ (fun j _ => c j)))
    (fun x => (den_pos (p x) (u x)).ne')

theorem continuous_step (A : Bi n) : Continuous (step A) := by
  have cr : Continuous (row A) := by unfold row E; fun_prop
  have cc : Continuous (col A) := by unfold col E; fun_prop
  exact (continuous_update continuous_fst cr).prodMk (continuous_update continuous_snd cc)

theorem fixed [NeZero n] (A : Bi n) : ∃ x : region n, step A x.val = x.val := by
  have maps (x : region n) : step A x.val ∈ region n :=
    ⟨normalized _ _ x.property.1,normalized _ _ x.property.2⟩
  let f : C(region n,region n) :=
    ⟨fun x => ⟨step A x.val,maps x⟩, ((continuous_step A).comp continuous_subtype_val).subtype_mk maps⟩
  have cv : Convex ℝ (region n) :=
    (convex_stdSimplex ℝ (Fin n)).prod (convex_stdSimplex ℝ (Fin n))
  have cp : IsCompact (region n) :=
    (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_stdSimplex ℝ (Fin n))
  have ne : (region n).Nonempty :=
    ⟨(Pi.single (0 : Fin n) 1,Pi.single (0 : Fin n) 1),
      single_mem_stdSimplex ℝ (0 : Fin n),single_mem_stdSimplex ℝ (0 : Fin n)⟩
  obtain ⟨x,eq⟩ := Batch2FP.brouwer_fixed_point _ cv cp ne f
  exact ⟨x,congrArg Subtype.val eq⟩
end GainFix

theorem nash_any {n : ℕ} [NeZero n] (A : Bi n) : ∃ p : Actions n, Nash A 0 p := by
  obtain ⟨x,eq⟩ := GainFix.fixed A
  refine ⟨(⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩),?_,?_⟩
  · intro i
    rw [add_zero]
    exact GainFix.no_gain _ (GainFix.row A x.val) x.property.1 (congrArg Prod.fst eq) i
  · intro j
    rw [add_zero]
    exact GainFix.no_gain _ (GainFix.col A x.val) x.property.2 (congrArg Prod.snd eq) j

theorem nash_exists {n : ℕ} [NeZero n] (A : Bi n) (_ha : bounded A) :
    ∃ p : Actions n, Nash A 0 p := nash_any A

#print axioms nash_any
#print axioms nash_exists
end
end Complexity
