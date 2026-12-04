import FrontGridProbability
import FrontTrialProbability
import FrontHistCost

/-! A single transcript-based query rule and decoder for a finite grid on one
private tape. All output events and the exact paid entry count are measurable. -/
namespace Paper01.FrontGridExecution

open MeasureTheory BinaryReduction.FrontTwoBatch Upper Upper.IntervalSolver
open FrontHistory FrontHistPolicy FrontHistLocal FrontPrivatePath FrontRoundRandom FrontTwoRate
noncomputable section

variable {n d k : ℕ} [NeZero n] (P : Params d k)

abbrev Tape (T : ℕ) := Fin T → Seeds
abbrev law (T : ℕ) := Measure.pi (fun _ : Fin T => seedLaw)

def threshold (M : ℕ) (i : Fin (M+1)) : ℝ := i.val / (M:ℝ)

def rule (l M T : ℕ) (z : Tape T) : Adaptive.Rule (Cell n) ℚ :=
  ask (policy P l (tapeAt z) (threshold M))

def finishHist (M T : ℕ) (e : ℝ) (h : Fin (M+1) → Hist n) : State (Fin n) (Fin n) :=
  FrontGrid.finish M e (fun i => output (h i) T (threshold M i) e) (pure n) (pure n)

def out (l M T : ℕ) (z : Tape T) (tr : Adaptive.Transcript (Cell n) ℚ) :
    State (Fin n) (Fin n) :=
  finishHist M T P.e (decode (policy P l (tapeAt z) (threshold M)) T tr)

abbrev transcript (l M T : ℕ) (A : Board n) (z : Tape T) :=
  Adaptive.run (rule P l M T z) (fun _ => A) (2*T)

theorem out_eq (l M T : ℕ) (A : Board n) (z : Tape T) :
    out P l M T z (transcript P l M T A z) =
      finishHist M T P.e (fun i => history P l A (tapeAt z) (threshold M i) T) := by
  apply congrArg (finishHist M T P.e)
  exact funext (concrete_run P l (threshold M) (tapeAt z) T A).2.2

theorem out_measurable (l M T : ℕ) (A : Board n) (p : State (Fin n) (Fin n) → Prop) :
    MeasurableSet {z | p (out P l M T z (transcript P l M T A z))} := by
  simp only [out_eq]
  apply FrontPrivatePath.joint_measurable
    (fun (i : Fin (M+1)) (z : Tape T) => history P l A (tapeAt z) (threshold M i) T)
    _ _ (fun h => p (finishHist M T P.e h))
  · intro i
    simpa only [FrontHistRandom.forward_eq] using
      FrontPrivatePath.finite_range (S:=fun _ => Probe n d l × Emp n k)
        (FrontHistRandom.atom P l A (threshold M i)) (FrontHistRandom.next P A) (empty n) T T
  · intro i h
    exact FrontHistRandom.history_measurable P l A (threshold M i) T (fun h' => h'=h)

/-- On all private tapes the observations meet the row/column count and the
hard batch budget. On the same event the two reported answers meet their
respective precision targets. The rule and decoder take no board argument. -/
theorem actual {l : ℕ} (M : ℕ) (A : Board n)
    (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1) (a s ξ : ℝ)
    (hM : 0<M) (prec : 1/(M:ℝ)+2*P.e ≤ s)
    (ha : 0<a) (ha1 : a≤1/2) (he : 0<P.e)
    (hbs : P.bs=small a P.e) (hbl : P.bl=large a P.e)
    (hξ : 0<ξ) (hξ' : ξ<1)
    (hd : d=FrontQueryRate.draws n a (P.e/16) ξ)
    (hl : l=FrontQueryRate.draws n (1/2) (P.e/16) ξ)
    (hk : k=DrawCounts.empiricalDraws n (P.e/16) ξ)
    (allocation : (M+1:ℝ)*((inner a P.e:ℝ)*(6*ξ))≤1/3) :
    let T := inner a P.e
    let tr := transcript P l M T A
    let result := fun z => out P l M T z (tr z)
    Measurable (fun z => Adaptive.queryCount (tr z)) ∧
      (∀ z, (tr z).length = 2*T ∧ Adaptive.queryCount (tr z) ≤ budget n (M+1) d l k T) ∧
      (∀ p : State (Fin n) (Fin n) → Prop, MeasurableSet {z | p (result z)}) ∧
      (2/3:ℝ) ≤ (law T).real {z | fullGap (mat A) (result z).row (result z).col ≤ s ∧
        |midpoint (result z)-gameValue (mat A)| ≤ s/2} := by
  dsimp only
  let T := inner a P.e
  refine ⟨FrontHistCost.paid_measurable P l (threshold M) A T, ?_, out_measurable P l M T A, ?_⟩
  · intro z
    have run := concrete_run P l (threshold M) (tapeAt z) T A
    exact ⟨run.1,run.2.1⟩
  · apply FrontGridProbability.joint (law T) unit hM he.le prec
      (fun z i => output (history P l A (tapeAt z) (threshold M i) T) T (threshold M i) P.e)
      (pure n) (pure n) _ (out_eq P l M T A)
    · intro i
      exact FrontTrialProbability.measurable P l A (threshold M i) T
    · intro i
      exact FrontTrialProbability.success P A unit a (threshold M i) ξ ha ha1 he hbs hbl
        hξ hξ' hd hl hk
    · exact allocation

#print axioms actual
end
end Paper01.FrontGridExecution
