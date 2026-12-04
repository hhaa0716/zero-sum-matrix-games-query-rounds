import NeedleTwo
import SparseMatching
import Mathlib.Probability.UniformOn

/-! Exact expected cost on the one-hole promise. The only randomness
is a uniform three-point tape; two of its tapes consume no entries. -/
namespace Paper01.NeedleSharp
open MeasureTheory ProbabilityTheory Adaptive ValueQueryModel Upper.SparseMatching
open scoped Classical
noncomputable section

abbrev Ω := Fin 3
abbrev law : Measure Ω := uniformOn Set.univ
variable {n : ℕ}
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Cell n → ℚ

def ask (R C : Finset (Fin n)) (w : Ω) : Rule (Cell n) ℚ :=
  fun t _ => if t = 0 ∧ w = 0 then (R ×ˢ C).toList else []

def out (R C : Finset (Fin n)) (b : ℝ) (w : Ω) (h : Transcript (Cell n) ℚ) : ℝ :=
  if w = 0 then
    if ∀ c ∈ C, ∃ r ∈ R, ((r,c),(1:ℚ)) ∈ h.headD [] then 1 else 1-b
  else if w = 1 then 1 else 1-b

def tr (R C : Finset (Fin n)) (A : Board n) (w : Ω) :=
  observe (ask R C) 1 (Function.curry A) w

theorem full (R C : Finset (Fin n)) (A : Board n) (b : ℝ) :
    out R C b 0 (tr R C A 0) =
      if ∀ c ∈ C, ∃ r ∈ R, A (r,c) = 1 then 1 else 1-b := by
  have mem (r c : Fin n) :
      ((r,c),(1:ℚ)) ∈ (tr R C A 0).headD [] ↔ r ∈ R ∧ c ∈ C ∧ A (r,c) = 1 := by
    simp [tr,observe,run,ask,List.mem_map,Function.curry,and_assoc]
  have eqv : (∀ c ∈ C, ∃ r ∈ R, ((r,c),(1:ℚ)) ∈ (tr R C A 0).headD []) ↔
      ∀ c ∈ C, ∃ r ∈ R, A (r,c) = 1 := by
    constructor
    · intro h c hc
      obtain ⟨r,hr,one⟩ := h c hc
      exact ⟨r,hr,((mem r c).1 one).2.2⟩
    · intro h c hc
      obtain ⟨r,hr,one⟩ := h c hc
      exact ⟨r,hr,(mem r c).2 ⟨hr,hc,one⟩⟩
  rw [out,if_pos (rfl : (0:Ω) = 0)]
  simp only [eqv]

private theorem single_mass (w : Ω) : law.real {w} = 1/3 := by
  change (uniformOn Set.univ {w}).toReal = _
  rw [uniformOn_univ]
  norm_num

private theorem two_mass {E : Set Ω} (k : Ω) (hk : k ≠ 0) (h0 : 0 ∈ E) (h : k ∈ E) :
    (2/3 : ℝ) ≤ law.real E := by
  have hs : Disjoint ({(0:Ω)} : Set Ω) {k} := Set.disjoint_singleton.2 (by simpa using hk.symm)
  have tot := measureReal_union hs (MeasurableSet.singleton k) (μ:=law)
  rw [single_mass,single_mass] at tot
  have inc : ({0} : Set Ω) ∪ {k} ⊆ E := Set.union_subset (Set.singleton_subset_iff.2 h0)
    (Set.singleton_subset_iff.2 h)
  linarith [measureReal_mono (μ:=law) inc]

private theorem paid (R C : Finset (Fin n)) (A : Board n) :
    (fun w : Ω => (queryCount (tr R C A w) : ℝ)) =
      ({(0:Ω)} : Set Ω).indicator (fun _ => (R.card:ℝ)*C.card) := by
  funext w
  by_cases h : w = 0 <;> simp [h,tr,observe,ask,run,queryCount]

theorem exact_one (R C : Finset (Fin n)) (A : Board n) (b : ℝ) :
    let v : ℝ := if ∀ c ∈ C, ∃ r ∈ R, A (r,c) = 1 then 1 else 1-b
    Performance law (ask R C) 1 (Function.curry A) (R.card * (C.card : ℝ)/3)
      {w | out R C b w (tr R C A w) = v} ∧
    (∫ w, (queryCount (tr R C A w) : ℝ) ∂law) = R.card * (C.card:ℝ)/3 := by
  have exact_bill : (∫ w, (queryCount (tr R C A w) : ℝ) ∂law) = R.card * (C.card:ℝ)/3 := by
    rw [paid,integral_indicator (MeasurableSet.singleton (0:Ω)),setIntegral_const,single_mass]
    simp only [smul_eq_mul]
    ring
  refine ⟨⟨measurable_of_finite _, ?_,exact_bill.le,Set.toFinite _ |>.measurableSet,?_⟩,exact_bill⟩
  · change Integrable (fun w : Ω => (queryCount (tr R C A w) : ℝ)) law
    rw [paid]
    exact (integrable_const _).indicator (MeasurableSet.singleton _)
  · by_cases pos : ∀ c ∈ C, ∃ r ∈ R, A (r,c) = 1
    · apply two_mass 1 (by decide)
      · exact full R C A b
      · change out R C b 1 _ = (if _ then _ else _)
        rw [if_pos pos]
        norm_num [out]
    · apply two_mass 2 (by decide)
      · exact full R C A b
      · change out R C b 2 _ = (if _ then _ else _)
        rw [if_neg pos]
        rw [out,if_neg (by decide : (2:Ω) ≠ 0),if_neg (by decide : (2:Ω) ≠ 1)]

#print axioms exact_one
end
end Paper01.NeedleSharp
