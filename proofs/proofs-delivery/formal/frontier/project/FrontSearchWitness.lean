import FrontSearchCore
import FrontGameSearch
import FrontSearchMass
import FrontDigitCoupling

/-! The same family hides a row that any successful equilibrium strategy
must use. The output of the simulated history is independent of its address. -/
namespace Paper01.FrontSearchWitness
open FrontEncoding FrontDigit Paper01.ValueQueryModel Paper01.PathCollision
open Adaptive BinaryReduction.WholeWindow MeasureTheory
noncomputable section

theorem hard (h l m R : ℕ) (hh : 0<h) (hm : 2≤m) (hr : R ≤ h*(l+1))
    (s : ℝ) (hs : s<1/(2*(h:ℝ)*((h:ℝ)*(l+1)+1))) :
    FrontSearchCore.Hard h (l+1) m R s (by omega) := by
  classical
  let : NeZero m := ⟨by omega⟩
  let n := dimension h l m
  let W := FrontDigit.World h l m
  let A (w : W) : MatrixInput n := FrontGame.board true (row w) (digit w)
  let γ := FrontSearchCore.mass h (l+1) s
  have hg : 0 < γ := FrontSearchCore.mass_pos h (l+1) hh s (by simpa using hs)
  let last (w : W) := rowIndex (FrontSearchMass.lastRole h l) (row w (FrontSearchMass.lastRole h l))
  refine ⟨W, inferInstance, inferInstance, A, ?_, ?_⟩
  · exact fun w i j => FrontGame.unit hh true (row w) (digit w) i j
  apply FrontTransfer.searchHard_of_sim A last R s _ _ γ
  · intro w out good
    have mass := FrontGame.strong_gap_mass hh (row w) (digit w) s out.1 out.2 good
    have eqc : (FrontPay.count h l : ℝ) = (h:ℝ)*(l+1)+1 := by
      unfold FrontPay.count
      push_cast
      ring
    rw [eqc] at mass
    simpa only [γ, FrontSearchCore.mass, Nat.cast_add, Nat.cast_one] using mass
  · intro B ask
    let rr (q : Cell n) := (rowCode h l m q.1).1
    let rx (q : Cell n) := (rowCode h l m q.1).2
    let bp (q : Cell n) := colBlock h l m q.2
    let vw (q : Cell n) := wordAt h l m q.2
    let f := capped ask B
    let tr (w : W) := run f (FrontDigitCoupling.simAt rr rx bp vw w) R
    obtain ⟨bad, size, agrees⟩ := FrontDigitCoupling.couple rr rx bp vw R B hr ask
    refine ⟨bad, tr, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_pow] using size
    · exact fun w hw => agrees w hw true
    · intro read
      have vis (u w : W) (hw : key R u = key R w) : tr u = tr w :=
        FrontDigitCoupling.sim_trace_visible rr rx bp vw f R hw
      have rare := FrontSearchMass.hidden hr (fun w => (read (tr w)).1)
        (fun u w e => congrArg (fun t => (read t).1) (vis u w e)) hg
      calc
        _ ≤ (Fintype.card W : ℝ) / (γ * ((m^(l+1) : ℕ) : ℝ)) := rare
        _ = _ := by push_cast; ring

theorem step_pos (h L : ℕ) (hh : 0<h) (hL : 0<L) (a s : ℝ) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) (R : ℕ) (q : ℕ→ℝ)
    (hq : FrontBudget.ExponentBudget a q)
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (runs : Family μ .rational .gap s R q) : h*L < R := by
  apply FrontSearchCore.step h L hh hL a s ha hs R q hq μ runs
  intro hr m hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  exact hard h l m R hh hm hr s (by simpa using hs)

theorem step (h L : ℕ) (hh : 0<h) (hL : 2≤L) (a s : ℝ) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) (R : ℕ) (q : ℕ→ℝ)
    (hq : FrontBudget.ExponentBudget a q)
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (runs : Family μ .rational .gap s R q) : h*L < R :=
  step_pos h L hh (by omega) a s ha hs R q hq μ runs

#print axioms hard
#print axioms step
end
end Paper01.FrontSearchWitness
