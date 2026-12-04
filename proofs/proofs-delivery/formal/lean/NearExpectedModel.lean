import NearExpected
import NearExpectedRates
import NearRisk

/-! Fixed-depth lower bound for the original Section 10 query tasks.
At a fixed dimension the solver may choose arbitrary private randomness,
batch functions and decoders before the matrix is supplied. -/
namespace Paper01.NearExpectedModel
open MeasureTheory Paper01.Adaptive Paper01.PathCollision
open NearModel NearAsymptotics NearExpectedRates

private theorem comparison {n r R : ℕ} [NeZero n] {ε q : ℝ}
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

/-- For each eligible depth and tolerance, the constant and the threshold
are independent of the private tape space, dimension-specific algorithm,
batch count below the cap, and worst-input expected budget. -/
theorem for_fixed_depth (r : ℕ) (hr : 2≤r) (t : Task) (ε : ℝ) (_hε : 0<ε)
    (hgap : (r:ℝ)*(factor t*ε)<1) :
    ∃ c > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R ≤ 2*r-1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ℝ), HasAlgorithm (n:=n) μ t ε R q → c*(n:ℝ)^(1+1/(r:ℝ)) ≤ q := by
  have hr' : 0 < r := by omega
  obtain ⟨N,hN⟩ := eventually_dimension hr' (sub_pos.mpr hgap)
  refine ⟨1/(1152*(r:ℝ)), by positivity, N, ?_⟩
  intro n hn _ R hrnd Ω _ μ _ q alg
  have h := comparison t hgap (hN n hn) hrnd μ alg
  exact conclude (hN n hn) h.1 h.2

#print axioms for_fixed_depth
end Paper01.NearExpectedModel
