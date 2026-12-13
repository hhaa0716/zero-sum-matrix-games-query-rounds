import M5Cap
import Q5Hybrid

namespace Review
open Paper01 Paper01.Adaptive Paper01.PathCollision
open BinaryReduction.FrontTwoBatch (Board)
open Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Batch2 Complexity Thin Finset
open scoped Classical
noncomputable section
variable {n J r : ℕ} {X : Type} {q e δ s : ℝ}

variable {R : Grid n J → X → Prop}

abbrev Outcomes (n J r : ℕ) {X : Type} (q : ℝ) (R : Grid n J → X → Prop) :=
  {g : Grid n J → Bool // ∃ c : Plan n J r X, ∀ a,
    g a = decide ((paid c.ask a r:ℝ) ≤ q ∧ R a (c.out a))}

def pickPlan (g : Outcomes n J r q R) := g.property.choose

theorem Can.common (h : Can r q e R) :
    ∃ p : Outcomes n J r q R → ℝ, Prob p ∧
      ∀ a, E p (fun g => (pickPlan g).bad q R a) ≤ e := by
  let D := Outcomes n J r q R
  let encode := fun c : Plan n J r X =>
    (⟨fun a => decide ((paid c.ask a r:ℝ) ≤ q ∧ R a (c.out a)),c,fun _ => rfl⟩ : D)
  have ex : Nonempty D := ⟨encode (h (fun _ => 0) (fun _ => le_rfl)).choose⟩
  apply remove_prior (fun a (g : D) => (pickPlan g).bad q R a)
  intro p hp
  obtain ⟨c,b⟩ := h p hp.1
  rw [hp.2,one_mul] at b
  let g := encode c
  refine ⟨_,single_mem_stdSimplex ℝ g, le_trans ?_ b⟩
  apply E_mono hp
  intro a
  have f : ((paid (pickPlan g).ask a r:ℝ) ≤ q ∧ R a ((pickPlan g).out a)) ↔
      ((paid c.ask a r:ℝ) ≤ q ∧ R a (c.out a)) :=
    decide_eq_decide.mp (g.property.choose_spec a).symm
  unfold E
  rw [sum_eq_single g]
  · simp only [Pi.single_eq_same,one_mul,Plan.bad,f,le_refl]
  · intro u _ ne;rw [Pi.single_eq_of_ne ne,zero_mul]
  · simp

theorem chanceReal {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {q : I → ℝ} (h : Prob q) (S : Set I) (f : I → ℝ) (he : E q f ≤ e)
    (hf : ∀ i, i ∉ S → f i = 1) (nn : ∀ i, 0 ≤ f i) :
    1-e ≤ (coins h).toMeasure.real S := by
  have a : (∫ i, S.indicator (fun _ => (1:ℝ)) i ∂(coins h).toMeasure) =
      (coins h).toMeasure.real S := integral_indicator_one (Set.toFinite S).measurableSet
  have b : (coins h).toMeasure.real S = E q (S.indicator (fun _ => 1)) := by
    rw [← a];simp [PMF.integral_eq_sum,coins,E,ENNReal.toReal_ofReal,h.1]
  rw [b]
  have c : E q (fun i => 1-f i) ≤ E q (S.indicator (fun _ => 1)) := by
    apply E_mono h
    intro i
    by_cases hi : i∈S
    · simp [hi,nn]
    · simp [hi,hf i hi]
  rw [E_sub,E_const h] at c
  linarith


def Solves (n : ℕ) [NeZero n] (D : InputClass) (r : ℕ) (q e : ℝ)
    (S : Board n → X → Prop) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (m : MeasurableSpace Ω), letI := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ MeasurableSingletonClass Ω ∧
    ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → X),
      ∀ A : MatrixInput n, Allowed D A →
      (∀ w, let tr := observe ask r A w
            (addresses tr).card = queryCount tr ∧ (queryCount tr:ℝ) ≤ q) ∧
      1-e ≤ μ.real {w | S (fun i => A i.1 i.2) (out w (observe ask r A w))}

theorem Can.solve [NeZero n] (h : Can r q e R) (hq : 0 < q) (D : InputClass)
    {S : Board n → X → Prop}
    (hit : ∀ A : Board n, (∀ c, A c ∈ Set.Icc (0:ℚ) 1) → ∀ x, R (grid J A) x → S A x) :
    Solves n D r q e S := by
  obtain ⟨p,hp,risk⟩ := h.common
  let Ω := Outcomes n J r q R
  let meas : MeasurableSpace Ω := ⊤
  let sg : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let ask := fun g : Ω => (pickPlan g).query q
  let out := fun g : Ω => (pickPlan g).read q
  refine ⟨Ω,inferInstance,meas,(coins hp).toMeasure,inferInstance,sg,ask,out,?_⟩
  intro A hA
  let L : Raw n := fun i => A i.1 i.2
  refine ⟨fun g => ⟨((pickPlan g).hard q hq L).1,((pickPlan g).hard q hq L).2.1⟩,?_⟩
  apply chanceReal hp _ _ (risk (grid J L))
  · intro g bad
    unfold Plan.bad
    split
    · rename_i good
      apply False.elim
      apply bad
      change S L ((pickPlan g).read q (run ((pickPlan g).query q) (fun _ => L) r))
      rw [((pickPlan g).hard q hq L).2.2,Plan.answer,if_pos good.1]
      exact hit L (fun i => allowed_bounded hA _ _) _ good.2
    · rfl
  · intro g; unfold Plan.bad;split <;> norm_num

#print axioms Can.common
#print axioms Can.solve
end
end Review
