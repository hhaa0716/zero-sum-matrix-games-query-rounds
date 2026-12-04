import DiagGoodHistory
import FrontHistRandom
import DiagPolicyRound
import FrontQueryRate

/-! For one fixed rational board and one threshold, the concrete history
decoder returns a sound one-sided reply unless one of the six sampling
requirements fails in a round. The bound is on the common private tape
also used to execute all the other threshold tests. -/
namespace Paper01.DiagTrialProbability

open MeasureTheory BinaryReduction.FrontTwoBatch Upper
open FrontHistLocal FrontHistPolicy FrontHistory FrontTwoRate
noncomputable section

variable {n d k l : ℕ} [NeZero n]

theorem measurable (P : Params d k) (l : ℕ) (A : Board n) (v : ℝ) (T : ℕ) :
    MeasurableSet {z : Fin T → FrontRoundRandom.Seeds |
      FrontGrid.Good (mat A) v P.e
        (output (history P l A (FrontPrivatePath.tapeAt z) v T) T v P.e)} :=
  FrontHistRandom.history_measurable P l A v T
    (fun h => FrontGrid.Good (mat A) v P.e (output h T v P.e))

theorem success (P : Params d k) (A : Board n)
    (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1) (a v ξ : ℝ)
    (ha : 0<a) (ha1 : a≤1/4) (he : 0<P.e)
    (hbs : P.bs=small a P.e) (hbl : P.bl=large a P.e)
    (hξ : 0<ξ) (hξ' : ξ<1)
    (hd : d=FrontQueryRate.draws n a (P.e/16) ξ)
    (hl : l=FrontQueryRate.draws n (1/4) (P.e/16) ξ)
    (hk : k=DrawCounts.empiricalDraws n (P.e/16) ξ) :
    let T := DiagTwoRate.inner a P.e
    1-(T:ℝ)*(6*ξ) ≤ (Measure.pi (fun _ : Fin T => FrontRoundRandom.seedLaw)).real
      {z | FrontGrid.Good (mat A) v P.e
        (output (history P l A (FrontPrivatePath.tapeAt z) v T) T v P.e)} := by
  dsimp only
  apply FrontHistRandom.history_success P A unit v
    (FrontQueryRate.cap n a) (FrontQueryRate.cap n (1/4)) (P.e/16) ξ
    (by unfold FrontQueryRate.cap; positivity) (by unfold FrontQueryRate.cap; positivity)
    (by positivity) hξ hξ' hd hl hk (DiagTwoRate.inner a P.e) (DiagGoodHistory.Inv (mat A) a P.e v)
    (fun h => FrontGrid.Good (mat A) v P.e (output h (DiagTwoRate.inner a P.e) v P.e))
  · intro t _ h inv p u covers accurate
    apply DiagGoodHistory.step inv _ _ _ _
      (rowScores_exact P.hemp u A) (colScores_exact P.hemp u A)
    exact DiagPolicyRound.excludes P A a v h t p u ha ha1 he hbs hbl unit covers accurate
  · exact DiagGoodHistory.terminal (mat A) a P.e v ha he
  · exact DiagGoodHistory.init (mat A) a P.e v

#print axioms success
end
end Paper01.DiagTrialProbability
