import WholeModel
import NearRiskCore

/-! Turn a bit-blind capped transcript into a lower bound in paper 01's
private-coin entry-query model. The joint case averages the original joint
success event; a marginal success event need not be measurable. -/
namespace Paper01.FrontTransfer

open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open BinaryReduction.WholeWindow MeasureTheory
open scoped Classical

variable {n : ℕ} [NeZero n] {W : Type*} [Fintype W] [Nonempty W]

noncomputable def val (A : MatrixInput n) : ℝ :=
  Paper01.Upper.IntervalSolver.gameValue (fun i j => (A i j : ℝ))

def cappedTrace (ask : Rule (Cell n) ℚ) (B R : ℕ) (A : MatrixInput n) :=
  run (capped ask B) (fun _ p => A p.1 p.2) R

def Coupled (A : Bool → W → MatrixInput n) (R : ℕ) (rho : ℝ) : Prop :=
  ∀ (B : ℕ) (ask : Rule (Cell n) ℚ), ∃ bad : Finset W,
    (bad.card : ℝ) ≤ (Fintype.card W : ℝ) * B * rho ∧
    ∀ w ∉ bad, cappedTrace ask B R (A false w) = cappedTrace ask B R (A true w)

private theorem no_common (t : Task) (usesValue : t = .value ∨ t = .both)
    {A₀ A₁ : MatrixInput n} {s : ℝ} (sep : s < val A₁ - val A₀) (z : Output t n) :
    Good A₀ s t z → ¬Good A₁ s t z := by
  have values (v : ℝ) (left : |v - val A₀| ≤ s/2) (right : |v - val A₁| ≤ s/2) : False := by
    have hu := (abs_le.mp left).2
    have hl := (abs_le.mp right).1
    linarith
  rcases usesValue with rfl | rfl
  · exact values z
  · exact fun h₀ h₁ => values z.1 h₀.1 h₁.1

/-- A solver for either value-bearing task pays the same constant-probability
collision cost, against any private randomness permitted by the paper. -/
theorem required (A : Bool → W → MatrixInput n) (R : ℕ) (s rho : ℝ)
    (bounded : ∀ b w, Allowed .rational (A b w))
    (separated : ∀ w, s < val (A true w) - val (A false w))
    (coupled : Coupled A R rho)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : Task) (usesValue : t = .value ∨ t = .both) (q : ℝ)
    (h : HasAlgorithm (n:=n) μ .rational t s R q) :
    (1/12 : ℝ) ≤ (⌈12*q⌉₊ : ℝ)*rho := by
  classical
  obtain ⟨ask, read, perf⟩ := h
  let F (i : Bool × W) := A i.1 i.2
  have hp (i : Bool × W) := perf (F i) (bounded i.1 i.2)
  have avg : (7/12:ℝ) ≤ 1/2 + (⌈12*q⌉₊ : ℝ)*rho := by
    apply RandomTransfer.average_after_capping μ ask (fun i (p : Cell n) => F i p.1 p.2) R
      (fun i ω tr => Good (F i) s t (read ω tr)) q
    · exact fun i => (hp i).mcost
    · exact fun i => (hp i).icost
    · exact fun i => (hp i).cost
    · exact fun i => (hp i).mwin
    · exact fun i => (hp i).win
    · intro ω
      let B := ⌈12*q⌉₊
      obtain ⟨bad,hcount,htr⟩ := coupled B (ask ω)
      let win (b : Bool) (w : W) :=
        Good (A b w) s t (read ω (cappedTrace (ask ω) B R (A b w)))
      apply NearRiskCore.bit_bound bad win ((B:ℝ)*rho)
      · calc
          _ ≤ (Fintype.card W : ℝ) * B * rho := hcount
          _ = _ := by ring
      · intro w hw h₀ h₁
        dsimp only [win] at h₀ h₁
        rw [htr w hw] at h₀
        exact no_common t usesValue (separated w) _ h₀ h₁
  linarith

theorem impossible (A : Bool → W → MatrixInput n) (R : ℕ) (s rho : ℝ)
    (bounded : ∀ b w, Allowed .rational (A b w))
    (separated : ∀ w, s < val (A true w) - val (A false w))
    (coupled : Coupled A R rho)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : Task) (usesValue : t = .value ∨ t = .both) (q : ℝ)
    (unlikely : (⌈12*q⌉₊ : ℝ)*rho < 1/12) :
    ¬HasAlgorithm (n:=n) μ .rational t s R q :=
  fun h => (not_le_of_gt unlikely) (required A R s rho bounded separated coupled μ t usesValue q h)

#print axioms required
#print axioms impossible
end Paper01.FrontTransfer
