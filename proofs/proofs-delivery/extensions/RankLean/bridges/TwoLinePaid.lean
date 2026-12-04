import OneBatchRank

/-! Bounds for the same raw one-batch transcript when repeated addresses are free. -/
namespace RankCheck.OneBatch

open MeasureTheory HiddenPath HiddenPath.Search Paper01 Paper01.Upper
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.Upper.DegreeOneCounting
open scoped Classical

/-- With at most one batch, its address list is determined by the private tape alone. -/
def paidCount {Ω : Type*} {n : ℕ} (ask : Ω → Rule (Cell n) ℚ)
    (rounds : ℕ) (w : Ω) : ℝ :=
  ((positions ask rounds w).toFinset.card : ℝ)

/-- The decoder sees the full ordered transcript, including repeated answers.
Only its success event must be measurable on each promised input. -/
theorem value_paid_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) [NeZero n] (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → ℝ) (rounds : ℕ) (hr : rounds ≤ 1)
    (ε q : ℝ) (hε : ε < 1/2) (hi : Integrable (paidCount ask rounds) μ)
    (hq : ∫ w, paidCount ask rounds w ∂μ ≤ q)
    (win : ∀ A : MatrixInput n, promised A →
      let W := {w | |out w (observe ask rounds A w) - IntervalSolver.gameValue (asReal A)| ≤ ε}
      MeasurableSet W ∧ (2/3:ℝ) ≤ μ.real W) :
    (n:ℝ)^2/3 ≤ q := by
  classical
  let A (u : Bool × Cell n) := board u.1 u.2.1 u.2.2
  let event (u : Bool × Cell n) : Set Ω := {w | |out w (observe ask rounds (A u) w) -
    IntervalSolver.gameValue (asReal (A u))| ≤ ε}
  have perf (u : Bool × Cell n) : MeasurableSet (event u) ∧ (2/3:ℝ) ≤ μ.real (event u) :=
    win (A u) (allowed u.1 u.2.1 u.2.2)
  have h := average μ event (fun u => (perf u).1) (fun u => (perf u).2)
    _ hi hq (base := (n:ℝ)^2) (by
      intro w
      let qs := (positions ask rounds w).toFinset
      have hcount := value_count qs.toList (fun u => w ∈ event u) (by
        intro z missed goodS goodW
        have hz : z ∉ positions ask rounds w := by simpa [qs] using missed
        change |out w (observe ask rounds (board false z.1 z.2) w) - _| ≤ ε at goodS
        change |out w (observe ask rounds (board true z.1 z.2) w) - _| ≤ ε at goodW
        dsimp [A] at goodS goodW
        rw [value] at goodS goodW
        rw [absent ask hr w z hz] at goodW
        simp at goodS goodW
        linarith [(abs_le.mp goodS).1,(abs_le.mp goodW).2])
      simpa [paidCount,qs] using hcount)
  simp [Fintype.card_prod,pow_two] at h ⊢
  nlinarith

/-- Direct distinct-address lower bound for strategy search on binary rank-one inputs. -/
theorem strategy_paid_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) [NeZero n] (ask : Ω → Rule (Cell n) ℚ)
    (row col : Ω → Transcript (Cell n) ℚ → IntervalSolver.Mix (Fin n))
    (rounds : ℕ) (hr : rounds ≤ 1) (s q : ℝ) (hs : s<1)
    (hi : Integrable (paidCount ask rounds) μ) (hq : ∫ w, paidCount ask rounds w ∂μ ≤ q)
    (win : ∀ A : MatrixInput n, promised A →
      let W := {w | IntervalSolver.fullGap (asReal A)
        (row w (observe ask rounds A w)) (col w (observe ask rounds A w)) ≤ s}
      MeasurableSet W ∧ (2/3:ℝ) ≤ μ.real W) :
    (2/3:ℝ)*(n:ℝ)^2 ≤ (n:ℝ)/(1-s) + q := by
  classical
  let A (z : Cell n) := board true z.1 z.2
  let event (z : Cell n) : Set Ω := {w | IntervalSolver.fullGap (asReal (A z))
    (row w (observe ask rounds (A z) w)) (col w (observe ask rounds (A z) w)) ≤ s}
  have perf (z : Cell n) : MeasurableSet (event z) ∧ (2/3:ℝ) ≤ μ.real (event z) :=
    win (A z) (allowed true z.1 z.2)
  have h := average μ event (fun z => (perf z).1) (fun z => (perf z).2)
    _ hi hq (base := (n:ℝ)/(1-s)) (by
      intro w
      let qs := (positions ask rounds w).toFinset
      have hcount := search_count qs.toList (fun z => w ∈ event z)
        (fun i => OutputMatch.lowerModelStrategy (col w (observe ask rounds (board false i 0) w)))
        (show 0 < 1-s by linarith) (by
          intro z missed good
          have hz : z ∉ positions ask rounds w := by simpa [qs] using missed
          have g := heavy z.1 z.2 _ _ s good
          change _ ≤ (col w (observe ask rounds (board true z.1 z.2) w)).val z.2 at g
          rw [absent ask hr w z hz,base_independent z.1 z.2 0] at g
          exact g)
      simpa [paidCount,qs] using hcount)
  simpa [Fintype.card_prod,pow_two] using h

end RankCheck.OneBatch
