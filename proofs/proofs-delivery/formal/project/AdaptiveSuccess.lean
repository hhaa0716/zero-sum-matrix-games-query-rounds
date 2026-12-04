import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Adaptive composition used for Section 4–5. A step picks its failure test
using the observed finite history. The new seed must be independent of that
history. The individual fixed-history sampling inequalities are inputs here. -/

open MeasureTheory ProbabilityTheory Set

namespace Paper01.Upper.AdaptiveSuccess

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Unnormalized conditional bounds on the failure event, separately on
each fiber of the previous history, combine without a union factor in
the number of possible histories. Null histories require no division. -/
theorem failure_from_histories {H : Type*} [Fintype H] (hist : Ω → H)
    (meas : ∀ h, MeasurableSet (hist ⁻¹' {h})) (bad : Set Ω) (ε : ℝ)
    (localBound : ∀ h, μ.real ((hist ⁻¹' {h}) ∩ bad) ≤ ε * μ.real (hist ⁻¹' {h})) :
    μ.real bad ≤ ε := by
  classical
  let cell (h : H) : Set Ω := hist ⁻¹' {h}
  have dis : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij ((show hist ω = i from hi).symm.trans (show hist ω = j from hj))
  have cover : (⋃ h : H, cell h) = univ := by
    ext ω
    simp [cell]
  have badCover : (⋃ h : H, cell h ∩ bad) = bad := by
    rw [← Set.iUnion_inter, cover, Set.univ_inter]
  have total : ∑ h, μ.real (cell h) = 1 := by
    rw [← measureReal_iUnion_fintype dis meas, cover, probReal_univ]
  calc
    μ.real bad = μ.real (⋃ h : H, cell h ∩ bad) := congrArg μ.real badCover.symm
    _ ≤ ∑ h, μ.real (cell h ∩ bad) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ h, ε * μ.real (cell h) := Finset.sum_le_sum (fun h _ => localBound h)
    _ = ε := by rw [← Finset.mul_sum, total, mul_one]

/-- A failure test on the new seed chosen using the old transcript. The law
of the seed can be an arbitrary probability law represented on the tape.
A test after the algorithm has stopped can be the empty event. -/
def badAt {H S : Type*} (hist : Ω → H) (seed : Ω → S) (test : H → Set S) : Set Ω :=
  {ω | seed ω ∈ test (hist ω)}

theorem fresh_call {H S : Type*} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] [MeasurableSpace S] (hist : Ω → H)
    (seed : Ω → S) (test : H → Set S) (ε : ℝ) (hh : Measurable hist)
    (hm : ∀ h, MeasurableSet (test h)) (fresh : IndepFun hist seed μ)
    (fixedHistory : ∀ h, μ.real (seed ⁻¹' test h) ≤ ε) :
    μ.real (badAt hist seed test) ≤ ε := by
  apply failure_from_histories μ hist (fun h => hh (measurableSet_singleton h)) _ _
  intro h
  have eq : (hist ⁻¹' {h}) ∩ badAt hist seed test =
      (hist ⁻¹' {h}) ∩ (seed ⁻¹' test h) := by
    ext ω
    change (hist ω = h ∧ seed ω ∈ test (hist ω)) ↔
      hist ω = h ∧ seed ω ∈ test h
    constructor
    · rintro ⟨hh', hp⟩
      exact ⟨hh', hh' ▸ hp⟩
    · rintro ⟨hh', hp⟩
      exact ⟨hh', hh'.symm ▸ hp⟩
  have factor := fresh.measure_inter_preimage_eq_mul {h} (test h)
    (measurableSet_singleton h) (hm h)
  rw [eq, measureReal_def, factor, ENNReal.toReal_mul]
  change μ.real (hist ⁻¹' {h}) * μ.real (seed ⁻¹' test h) ≤ _
  calc
    _ ≤ μ.real (hist ⁻¹' {h}) * ε :=
      mul_le_mul_of_nonneg_left (fixedHistory h) measureReal_nonneg
    _ = _ := mul_comm _ _

theorem measurable_badAt {H S : Type*} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] [MeasurableSpace S] (hist : Ω → H)
    (seed : Ω → S) (test : H → Set S) (hh : Measurable hist) (hs : Measurable seed)
    (ht : ∀ h, MeasurableSet (test h)) : MeasurableSet (badAt hist seed test) := by
  have eq : badAt hist seed test = ⋃ h : H, hist ⁻¹' {h} ∩ seed ⁻¹' (test h) := by
    ext ω
    simp [badAt]
  rw [eq]
  exact MeasurableSet.iUnion (fun h => (hh (measurableSet_singleton _)).inter (hs (ht h)))

/-- Finite adaptive schedules, with any (possibly history-dependent)
failure tests at each call. No independence *between* failures is required. -/
theorem joint_success {N : ℕ} {H S : Fin N → Type*}
    [∀ t, Fintype (H t)] [∀ t, MeasurableSpace (H t)]
    [∀ t, MeasurableSingletonClass (H t)] [∀ t, MeasurableSpace (S t)]
    (hist : ∀ t, Ω → H t) (seed : ∀ t, Ω → S t) (test : ∀ t, H t → Set (S t))
    (ε : Fin N → ℝ) (hh : ∀ t, Measurable (hist t)) (hs : ∀ t, Measurable (seed t))
    (hm : ∀ t h, MeasurableSet (test t h)) (fresh : ∀ t, IndepFun (hist t) (seed t) μ)
    (fixedHistory : ∀ t h, μ.real (seed t ⁻¹' test t h) ≤ ε t) :
    1 - ∑ t, ε t ≤ μ.real (⋃ t, badAt (hist t) (seed t) (test t))ᶜ := by
  let failures t := badAt (hist t) (seed t) (test t)
  have each t : μ.real (failures t) ≤ ε t :=
    fresh_call μ (hist t) (seed t) (test t) _ (hh t) (hm t) (fresh t) (fixedHistory t)
  have ub : μ.real (⋃ t, failures t) ≤ ∑ t, ε t :=
    (measureReal_iUnion_fintype_le failures).trans (Finset.sum_le_sum fun t _ => each t)
  have hm' : MeasurableSet (⋃ t, failures t) :=
    MeasurableSet.iUnion (fun t => measurable_badAt (hist t) (seed t) (test t) (hh t) (hs t) (hm t))
  change 1 - ∑ t, ε t ≤ μ.real (⋃ t, failures t)ᶜ
  rw [measureReal_compl hm', probReal_univ]
  linarith

/-- With a uniform allocation as in a precomputed schedule, N per-call
failure budgets cost N*ξ in the union bound. -/
theorem five_sixths {N : ℕ} {ξ p : ℝ}
    (h : 1 - ∑ _t : Fin N, ξ ≤ p) (budget : (N : ℝ) * ξ ≤ 1/6) :
    (5/6 : ℝ) ≤ p := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- Execute an entire proposed batch only if it fits its allowance.
Observation and state updates happen after the batch was selected. -/
def capped {State Cell : Type*}
    (ask : ℕ → State → List Cell) (observe : State → List Cell → State) :
    List ℕ → ℕ → State → State × ℕ × Bool
  | [], _, s => (s, 0, false)
  | limit :: limits, t, s =>
      let batch := ask t s
      if batch.length ≤ limit then
        let r := capped ask observe limits (t+1) (observe s batch)
        (r.1, batch.length + r.2.1, r.2.2)
      else (s, 0, true)

theorem capped_cost {State Cell : Type*} (ask : ℕ → State → List Cell)
    (observe : State → List Cell → State) (limits : List ℕ) (t : ℕ) (s : State) :
    (capped ask observe limits t s).2.1 ≤ limits.sum := by
  induction limits generalizing t s with
  | nil => simp [capped]
  | cons b bs ih =>
    by_cases fit : (ask t s).length ≤ b
    · simp only [capped, fit, if_true, List.sum_cons]
      exact Nat.add_le_add fit (ih _ _)
    · simp [capped, fit]

/-- The batch produced by the uncapped algorithm fits on every step of the
actual path. The condition depends on earlier answers through its state. -/
def pathFits {State Cell : Type*} (ask : ℕ → State → List Cell)
    (observe : State → List Cell → State) : List ℕ → ℕ → State → Prop
  | [], _, _ => True
  | b :: bs, t, s =>
    (ask t s).length ≤ b ∧ pathFits ask observe bs (t+1) (observe s (ask t s))

def runPlain {State Cell : Type*} (ask : ℕ → State → List Cell)
    (observe : State → List Cell → State) : ℕ → ℕ → State → State
  | 0, _, s => s
  | n+1, t, s => runPlain ask observe n (t+1) (observe s (ask t s))

/-- On a path where every batch fits, capping preserves the terminal state
of the adaptive algorithm and never reports failure. -/
theorem capped_agrees {State Cell : Type*} (ask : ℕ → State → List Cell)
    (observe : State → List Cell → State) (limits : List ℕ) (t : ℕ) (s : State)
    (fits : pathFits ask observe limits t s) :
    (capped ask observe limits t s).1 = runPlain ask observe limits.length t s ∧
      (capped ask observe limits t s).2.2 = false := by
  induction limits generalizing t s with
  | nil => simp [capped, runPlain]
  | cons b bs ih =>
    obtain ⟨fit, later⟩ := fits
    simpa only [capped, fit, if_true, List.length_cons, runPlain] using ih _ _ later

/-- A high-probability certificate for the uncapped state on fitting paths
transfers to a high-probability correct capped output. Budget control also
holds on the failure tapes. -/
theorem capped_output_guarantee {State Cell : Type*} (asks : Ω → ℕ → State → List Cell)
    (observe : State → List Cell → State) (limits : List ℕ) (s : State)
    (valid : State → Prop) (good : Set Ω) (p : ℝ) (prob : p ≤ μ.real good)
    (fit : ∀ ω ∈ good, pathFits (asks ω) observe limits 0 s)
    (cert : ∀ ω ∈ good, valid (runPlain (asks ω) observe limits.length 0 s)) :
    (∀ ω, (capped (asks ω) observe limits 0 s).2.1 ≤ limits.sum) ∧
    p ≤ μ.real {ω | (capped (asks ω) observe limits 0 s).2.2 = false ∧
                     valid (capped (asks ω) observe limits 0 s).1} := by
  refine ⟨fun ω => capped_cost _ _ _ _ _, prob.trans (measureReal_mono ?_)⟩
  intro ω hw
  have agree := capped_agrees (asks ω) observe limits 0 s (fit ω hw)
  exact ⟨agree.2, agree.1.symm ▸ cert ω hw⟩

#print axioms fresh_call
#print axioms joint_success
#print axioms capped_cost
#print axioms capped_agrees
#print axioms capped_output_guarantee

end Paper01.Upper.AdaptiveSuccess
