import FrontGridExecution
import DiagWindowDecode

/-! A finite window of concurrent threshold trials, on the original cached
entry-query transcript. The scalar decoder uses the window only to supply
virtual endpoint labels. All tapes obey the cost bound even if the game
value lies outside the proposed window. -/
namespace Paper01.DiagWindowExecution

open MeasureTheory Finset BinaryReduction.FrontTwoBatch Upper Upper.IntervalSolver
open FrontHistory FrontHistPolicy FrontHistLocal FrontPrivatePath FrontRoundRandom
noncomputable section

variable {n d k : ℕ} [NeZero n] (P : Params d k)

abbrev Tape (T : ℕ) := FrontGridExecution.Tape T
abbrev law (T : ℕ) := FrontGridExecution.law T

def rule (l M T : ℕ) (lo hi : ℝ) (z : Tape T) : Adaptive.Rule (Cell n) ℚ :=
  ask (policy P l (tapeAt z) (DiagWindowDecode.grid lo hi M))

def finishHist (M T : ℕ) (lo hi e : ℝ) (h : Fin (M+1) → Hist n) : ℝ :=
  DiagWindowDecode.finish lo hi M
    (fun i => output (h i) T (DiagWindowDecode.grid lo hi M i) e)

def out (l M T : ℕ) (lo hi : ℝ) (z : Tape T) (tr : Adaptive.Transcript (Cell n) ℚ) : ℝ :=
  finishHist M T lo hi P.e
    (decode (policy P l (tapeAt z) (DiagWindowDecode.grid lo hi M)) T tr)

abbrev transcript (l M T : ℕ) (lo hi : ℝ) (A : Board n) (z : Tape T) :=
  Adaptive.run (rule P l M T lo hi z) (fun _ => A) (2*T)

theorem out_eq (l M T : ℕ) (lo hi : ℝ) (A : Board n) (z : Tape T) :
    out P l M T lo hi z (transcript P l M T lo hi A z) =
      finishHist M T lo hi P.e
        (fun i => history P l A (tapeAt z) (DiagWindowDecode.grid lo hi M i) T) := by
  apply congrArg (finishHist M T lo hi P.e)
  exact funext (concrete_run P l (DiagWindowDecode.grid lo hi M) (tapeAt z) T A).2.2

theorem out_measurable (l M T : ℕ) (lo hi : ℝ) (A : Board n) (p : ℝ → Prop) :
    MeasurableSet {z | p (out P l M T lo hi z (transcript P l M T lo hi A z))} := by
  simp only [out_eq]
  apply FrontPrivatePath.joint_measurable
    (fun (i : Fin (M+1)) (z : Tape T) =>
      history P l A (tapeAt z) (DiagWindowDecode.grid lo hi M i) T)
    _ _ (fun h => p (finishHist M T lo hi P.e h))
  · intro i
    exact FrontHistRandom.history_finite P l A (DiagWindowDecode.grid lo hi M i) T
  · intro i h
    exact FrontHistRandom.history_measurable P l A (DiagWindowDecode.grid lo hi M i) T (fun h' => h'=h)

/-- Bounds and measurability do not assume that the pilot window was correct. -/
theorem resources (l M T : ℕ) (lo hi : ℝ) (A : Board n) :
    let tr := transcript P l M T lo hi A
    Measurable (fun z => Adaptive.queryCount (tr z)) ∧
      (∀ z, (tr z).length = 2*T ∧ Adaptive.queryCount (tr z) ≤ budget n (M+1) d l k T) ∧
      (∀ p : ℝ → Prop, MeasurableSet {z | p (out P l M T lo hi z (tr z))}) := by
  dsimp only
  refine ⟨FrontHistCost.paid_measurable P l (DiagWindowDecode.grid lo hi M) A T, ?_,
    out_measurable P l M T lo hi A⟩
  intro z
  have h := concrete_run P l (DiagWindowDecode.grid lo hi M) (tapeAt z) T A
  exact ⟨h.1,h.2.1⟩

/-- The common tape may be shared by all thresholds. Their good events
need only the indicated one-threshold marginal probability. -/
theorem success (l M T : ℕ) (lo hi ε : ℝ) (A : Board n)
    (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1) (hM : 0<M) (he : 0≤P.e)
    (hlo : lo ≤ gameValue (mat A)) (hhi : gameValue (mat A) ≤ hi)
    (each : ∀ v : ℝ, 1-ε ≤ (law T).real {z | FrontGrid.Good (mat A) v P.e
      (output (history P l A (tapeAt z) v T) T v P.e)}) :
    1-((M:ℝ)+1)*ε ≤ (law T).real {z |
      |out P l M T lo hi z (transcript P l M T lo hi A z) - gameValue (mat A)|
        ≤ (hi-lo)/(2*(M:ℝ)) + P.e} := by
  let v := DiagWindowDecode.grid lo hi M
  let E (i : Fin (M+1)) : Set (Tape T) := {z | FrontGrid.Good (mat A) (v i) P.e
    (output (history P l A (tapeAt z) (v i) T) T (v i) P.e)}
  have allwin := FrontGridProbability.simultaneous (law T) E (fun _ => ε)
    (fun i => FrontTrialProbability.measurable P l A (v i) T) (fun i => each (v i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at allwin
  apply allwin.trans (measureReal_mono ?_)
  intro z hz
  change |out P l M T lo hi z (transcript P l M T lo hi A z) - gameValue (mat A)| ≤ _
  rw [out_eq]
  exact DiagWindowDecode.finish_correct unit (FrontHistory.pure n) (FrontHistory.pure n)
    hM hlo hhi he _ hz

#print axioms resources
#print axioms success
end
end Paper01.DiagWindowExecution

