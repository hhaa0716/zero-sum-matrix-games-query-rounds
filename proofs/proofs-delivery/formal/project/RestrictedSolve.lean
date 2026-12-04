import DenseTransfer
import GameAlternative
import Mathlib.Tactic.FunProp

/-! Existence of the constrained matrix saddle used in Section 3 over real
mixed strategies. Filling and the feasible set depend only on observed rows
and columns. -/
namespace Paper01.Upper.RestrictedSolve

open Paper01.Upper.DenseTransfer
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

theorem dot_combo {S : Type*} [Fintype S] (a b : ℝ) (x y f : S → ℝ) :
    dot (a • x + b • y) f = a * dot x f + b * dot y f := by
  simp [dot, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem dot_continuous {S : Type*} [Fintype S] (f : S → ℝ) :
    Continuous (fun x : S → ℝ => dot x f) := by
  unfold dot
  fun_prop

/-- Simultaneous primal and dual guarantees for arbitrary nonempty compact
convex column domain. In the paper, Y is the simplex restricted by the
previously observed row inequalities. -/
theorem solve [Nonempty I] (M : I → J → ℝ) (Y : Set (J → ℝ)) (ne : Y.Nonempty)
    (hc : Convex ℝ Y) (hk : IsCompact Y) :
    ∃ y ∈ Y, ∃ x : I → ℝ, Simplex x ∧ ∃ w : ℝ,
      (∀ i, dot y (M i) ≤ w) ∧ (∀ z ∈ Y, w ≤ dot z (fun j => dot x (fun i => M i j))) := by
  obtain ⟨y, hy, x, hx, hprimal, hdual⟩ :=
    Paper01.GameAlternative.restricted_saddle M Y ne hc hk
  refine ⟨y,hy,x,hx,Paper01.GameAlternative.pay M y x,?_,?_⟩
  · exact fun i => by simpa only [dot, mul_comm] using hprimal i
  · intro z hz
    have h := hdual z hz
    rw [Paper01.GameAlternative.pay_swap M z x] at h
    simpa only [Paper01.GameAlternative.dot_apply, dot, mul_comm] using h

def feasible (A : I → J → ℝ) (B : Set I) (c : ℝ) : Set (J → ℝ) :=
  stdSimplex ℝ J ∩ {y | ∀ i ∈ B, dot y (A i) ≤ c}

omit [Fintype I] in
theorem feasible_convex (A : I → J → ℝ) (B : Set I) (c : ℝ) :
    Convex ℝ (feasible A B c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ J hx.1 hy.1 ha hb hab, ?_⟩
  intro i hi
  rw [dot_combo]
  calc
    _ ≤ a*c+b*c := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i hi) ha)
                                (mul_le_mul_of_nonneg_left (hy.2 i hi) hb)
    _ = c := by rw [← add_mul, hab, one_mul]

omit [Fintype I] in
theorem feasible_compact (A : I → J → ℝ) (B : Set I) (c : ℝ) :
    IsCompact (feasible A B c) := by
  apply (isCompact_stdSimplex ℝ J).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter fun _ => isClosed_le (dot_continuous (A i)) continuous_const)

/-- Both certificates used in the dense transfer follow directly from the
finite observed matrix and feasibility at the old threshold. -/
theorem local_solve [Nonempty I] (A : I → J → ℝ) (B : Set I) (sample : Set J)
    {v δ : ℝ} (hδ : 0 ≤ δ) {p : J → ℝ} (hp : p ∈ feasible A B v) :
    ∃ y ∈ feasible A B (v+δ), ∃ x : I → ℝ, Simplex x ∧ ∃ w : ℝ,
      (∀ i, dot y (filled A B sample i) ≤ w) ∧
      (∀ z ∈ feasible A B (v+δ), w ≤ dot z (fun j => dot x (fun i => filled A B sample i j))) := by
  apply solve (filled A B sample) _ _ (feasible_convex _ _ _) (feasible_compact _ _ _)
  exact ⟨p, hp.1, fun i hi => le_trans (hp.2 i hi) (by linarith)⟩

omit [Fintype I] in
/-- Indistinguishable inputs provide exactly the same optimization problem. -/
theorem observed_problem {A A' : I → J → ℝ} (B : Set I) (sample : Set J) (c : ℝ)
    (agree : ∀ i j, i ∈ B ∨ j ∈ sample → A i j = A' i j) :
    filled A B sample = filled A' B sample ∧ feasible A B c = feasible A' B c := by
  constructor
  · funext i j
    unfold filled
    split <;> simp_all
  · ext z
    have hrow : ∀ i ∈ B, A i = A' i := fun i hi => funext fun j => agree i j (Or.inl hi)
    constructor
    · intro hz
      exact ⟨hz.1, fun i hi => hrow i hi ▸ hz.2 i hi⟩
    · intro hz
      exact ⟨hz.1, fun i hi => (hrow i hi).symm ▸ hz.2 i hi⟩

structure Result (I J : Type*) where
  columns : J → ℝ
  rows : I → ℝ
  value : ℝ

def Valid (M : I → J → ℝ) (Y : Set (J → ℝ)) (r : Result I J) : Prop :=
  r.columns ∈ Y ∧ Simplex r.rows ∧ (∀ i, dot r.columns (M i) ≤ r.value) ∧
    ∀ z ∈ Y, r.value ≤ dot z (fun j => dot r.rows (fun i => M i j))

/-- Fix the same tie breaking whenever the known optimization problem agrees.
Only query complexity is modeled; the choice uses unrestricted local work. -/
noncomputable def pick (M : I → J → ℝ) (Y : Set (J → ℝ)) : Option (Result I J) :=
  open Classical in
  if h : ∃ r, Valid M Y r then some h.choose else none

theorem pick_local [Nonempty I] (A : I → J → ℝ) (B : Set I) (sample : Set J)
    {v δ : ℝ} (hδ : 0 ≤ δ) {p : J → ℝ} (hp : p ∈ feasible A B v) :
    ∃ r, pick (filled A B sample) (feasible A B (v+δ)) = some r ∧
      Valid (filled A B sample) (feasible A B (v+δ)) r := by
  obtain ⟨y, hy, x, hx, w, h₁, h₂⟩ := local_solve A B sample hδ hp
  have h : ∃ r, Valid (filled A B sample) (feasible A B (v+δ)) r :=
    ⟨⟨y,x,w⟩,hy,hx,h₁,h₂⟩
  exact ⟨h.choose, by simp [pick,h], h.choose_spec⟩

theorem pick_agrees {A A' : I → J → ℝ} (B : Set I) (sample : Set J) (c : ℝ)
    (agree : ∀ i j, i ∈ B ∨ j ∈ sample → A i j = A' i j) :
    pick (filled A B sample) (feasible A B c) = pick (filled A' B sample) (feasible A' B c) := by
  obtain ⟨hm, hY⟩ := observed_problem B sample c agree
  rw [hm, hY]

#print axioms solve
#print axioms local_solve
#print axioms observed_problem
#print axioms pick_local
#print axioms pick_agrees

end Paper01.Upper.RestrictedSolve
