import Endpoint14.OnePhysical
import Endpoint14.OneRandomized

/-! Transfer the arbitrary-tape lower bound on the hidden word dictionary
to the distinct physical entries of a padded square matrix. The narrow
table (false) has the larger value. -/
namespace Endpoint14.OneLower

open Paper01.Adaptive ReplayPhase OnePhysical OneRandomized OneDelayed Coupling MeasureTheory
noncomputable section

variable {n k R m : ℕ} {Ω : Type*}

def realRun (row : Fin n → Option (OneBoard.Row k R) × Bool)
    (col : Fin n → OneBoard.Col k m × Bool) (ask : Rule (Fin n × Fin n) ℚ)
    (rounds : ℕ) (w : World k R m) (b : Bool) :=
  run ask (fun _ q => matrix (slots w) (secret w) b row col q.1 q.2) rounds

theorem expected_purchases [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (row : Fin n → Option (OneBoard.Row k R) × Bool) (col : Fin n → OneBoard.Col k m × Bool)
    (ask : Ω → Rule (Fin n × Fin n) ℚ) (out : Ω → Transcript (Fin n × Fin n) ℚ → ℝ)
    (rounds cap : ℕ) (early : rounds ≤ k+1) (capPos : 0 < cap) (hR : 0 < R) (hm : 0 < m)
    (rate : (cap:ℝ)/((R:ℝ)*m) < 1/6) (v : Bool → ℝ) (s : ℝ)
    (gap : 2*s < v false-v true) (S : Bool → World k R m → Set Ω)
    (meas : ∀ b w, MeasurableSet (S b w)) (win : ∀ b w, (2:ℝ)/3 ≤ μ.real (S b w))
    (correct : ∀ b w ω, ω ∈ S b w →
      |out ω (realRun row col (ask ω) rounds w b)-v b| ≤ s)
    (costMeas : ∀ b w, MeasurableSet {ω | distinctQueries (realRun row col (ask ω) rounds w b) ≤ cap})
    (costInt : ∀ b w, Integrable (fun ω =>
      (distinctQueries (realRun row col (ask ω) rounds w b) : ℝ)) μ) :
    ∃ b w, (cap:ℝ)/12 < ∫ ω, (distinctQueries (realRun row col (ask ω) rounds w b) : ℝ) ∂μ := by
  let fallback : OneBoard.Row k R := (0,⟨0,hR⟩)
  let A := fun ω => coreAsk fallback row col (ask ω)
  let D := fun ω h => -out ω (restore fallback row col (ask ω) rounds h)
  have est (b : Bool) (w : World k R m) (ω : Ω) :
      (fixedInput A D rounds w).estimate b ω = -out ω (realRun row col (ask ω) rounds w b) :=
    congrArg (fun h => -out ω h) (transfer fallback row col (ask ω) rounds (slots w) (secret w) b).1
  have pay (b : Bool) (w : World k R m) (ω : Ω) :
      cost (fixedInput A D rounds w) b ω = distinctQueries (realRun row col (ask ω) rounds w b) :=
    (transfer fallback row col (ask ω) rounds (slots w) (secret w) b).2
  have correct' (b : Bool) (w : World k R m) (ω : Ω) (hw : ω ∈ S b w) :
      |(fixedInput A D rounds w).estimate b ω - (-v b)| ≤ s := by
    rw [est, show -out ω (realRun row col (ask ω) rounds w b) - -v b =
      -(out ω (realRun row col (ask ω) rounds w b) - v b) by ring, abs_neg]
    exact correct b w ω hw
  obtain ⟨b,w,h⟩ := expected_cost_witness μ A D rounds cap early capPos hR hm rate
    (fun b => -v b) s (by linarith) S meas win correct'
    (fun b w => by simpa only [pay] using costMeas b w)
    (fun b w => by simpa only [pay] using costInt b w)
  exact ⟨b,w,by simpa only [pay] using h⟩

end
end Endpoint14.OneLower
