import WholeJointLower
/-! These two counting lemmas reproduce the preceding manuscript's private
arguments from NearExpectedModel and WholeJointLower, with public names.
The terms already work at every positive depth, including one. -/
namespace Paper01.NearExpectedModel
open MeasureTheory Paper01.Adaptive Paper01.PathCollision
open NearModel NearAsymptotics NearExpectedRates
theorem unified_comparison {n r R : ℕ} [NeZero n] {ε q : ℝ}
    (t : Task) (hgap : (r:ℝ)*(factor t*ε) < 1)
    (dim : Dimension n r (1-(r:ℝ)*(factor t*ε)))
    (hrnd : R ≤ 2*r-1) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (alg : HasAlgorithm (n:=n) μ t ε R q) :
    0 ≤ q ∧ (7/12:ℝ) ≤ 1/2+(⌈12*q⌉₊:ℝ)*collision n r := by
  let F (w : NearSimulation.World n) :=
    NearBoards.board r (size n r) w.1 w.2 false
  have binary (w : NearSimulation.World n) : Binary (F w) :=
    NearBoards.binary _ _ _ _ _
  cases t with
  | gap =>
    simp only [factor, one_mul] at dim hgap
    let c := 1-(r:ℝ)*ε
    have hc : 0<c := sub_pos.mpr hgap
    let risk (B : ℕ) := B*collision n r + 1/(c*(size n r (r-1):ℝ))
    have h := NearExpected.transfer μ .gap ε q R F binary alg risk
      (fun B ask out => NearRisk.hard_gap r (size n r) dim.thresholds dim.fit R B
        hrnd ε (collision n r) dim.nonnegative dim.ratios hc ask out)
    refine ⟨h.1, h.2.trans ?_⟩
    dsimp only [risk,c]
    linarith only [dim.tail]
  | ordinary =>
    simp only [factor] at dim hgap
    have eq : (r:ℝ)*(2*ε) = 2*(r:ℝ)*ε := by ring
    rw [eq] at dim hgap
    let c := 1-2*(r:ℝ)*ε
    have hc : 0<c := sub_pos.mpr hgap
    let risk (B : ℕ) := B*collision n r + 1/(c*(size n r (r-1):ℝ))
    have h := NearExpected.transfer μ .ordinary ε q R F binary alg risk
      (fun B ask out => NearRisk.hard_ordinary r (size n r) dim.thresholds dim.fit R B
        hrnd ε (collision n r) dim.nonnegative dim.ratios hc ask out)
    refine ⟨h.1, h.2.trans ?_⟩
    dsimp only [risk,c]
    linarith only [dim.tail]
  | value =>
    simp only [factor] at hgap
    have hr : 0 < (r:ℝ) := by exact_mod_cast dim.thresholds.positive
    have sep : 2*ε < 1/(r:ℝ) := (lt_div_iff₀ hr).mpr (by nlinarith only [hgap])
    let G (i : Bool × NearSimulation.World n) :=
      NearBoards.board r (size n r) i.2.1 i.2.2 i.1
    have hb (i : Bool × NearSimulation.World n) : Binary (G i) :=
      NearBoards.binary _ _ _ _ _
    apply NearExpected.transfer μ .value ε q R G hb alg (fun B => 1/2+B*collision n r)
    exact fun B ask out => NearRisk.hard_value r (size n r) dim.thresholds dim.fit R B
      hrnd ε (collision n r) dim.nonnegative dim.ratios sep ask out


end Paper01.NearExpectedModel
namespace BinaryReduction.WholeJointLower
open MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper Paper01.NearAsymptotics Paper01.NearExpectedRates
open scoped Classical
theorem unified_cost_lower {n r R : ℕ} [NeZero n] {s q : ℝ} (sep : (r:ℝ)*s<1)
    (dim : Dimension n r (1-(r:ℝ)*s)) (batches : R ≤ 2*r-1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : HasAlgorithm (n:=n) μ s R q) :
    (1/(1152*(r:ℝ)))*(n:ℝ)^(1+1/(r:ℝ)) ≤ q := by
  classical
  obtain ⟨ask,out,perf⟩ := alg
  let I := Bool × NearSimulation.World n
  let F (i : I) := NearBoards.board r (size n r) i.2.1 i.2.2 i.1
  have hp (i : I) := perf (F i) (NearBoards.binary _ _ _ _ _)
  have hr : 0 < (r:ℝ) := by exact_mod_cast dim.thresholds.positive
  have separated : 2*(s/2) < 1/(r:ℝ) := (lt_div_iff₀ hr).mpr (by linarith only [sep])
  apply conclude dim
  · let i : I := Classical.choice inferInstance
    exact (integral_nonneg (fun w => Nat.cast_nonneg (queryCount (observe ask R (F i) w)))).trans
      (hp i).cost
  · apply RandomTransfer.average_after_capping μ ask (fun i (p : Cell n) => F i p.1 p.2) R
      (fun i w tr => Good (F i) s (out w tr)) q
    · exact fun i => (hp i).mcost
    · exact fun i => (hp i).icost
    · exact fun i => (hp i).cost
    · exact fun i => (hp i).mwin
    · exact fun i => (hp i).win
    · intro w
      have hard := NearRisk.hard_value r (size n r) dim.thresholds dim.fit R ⌈12*q⌉₊
        batches (s/2) (collision n r) dim.nonnegative dim.ratios separated (ask w)
        (fun tr => (out w tr).1)
      apply le_trans _ hard
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩


end BinaryReduction.WholeJointLower

#print axioms Paper01.NearExpectedModel.unified_comparison
#print axioms BinaryReduction.WholeJointLower.unified_cost_lower
