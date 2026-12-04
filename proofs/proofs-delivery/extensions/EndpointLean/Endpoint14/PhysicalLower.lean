import Endpoint14.PhysicalReplay
import Endpoint14.Dedup
import Endpoint14.Randomized

/-! The conflict calculation applies to the physical input's actual
estimator and number of distinct purchases, for arbitrary private tapes. -/
namespace Endpoint14.PhysicalLower

open PrefixCount PhysicalTree PhysicalReplay TreeWeights Randomized
open Paper01.Adaptive ReplayPhase MeasureTheory Coupling

noncomputable section

variable {a k R m g : ℕ} {P : Type} {Ω : Type*}

def value (a k g : ℕ) (b : Bool) : ℚ :=
  if b then 1/2 + 1/(2*((denominator a (2^a*(k+1)) : ℚ)+g)) else 1/2

def oracle (layout : P → LayoutCell a k R m g) (w : World a k R m) (b : Bool) : P → ℚ :=
  fun q => physical w b g (layout q).1 (layout q).2

def history (layout : P → LayoutCell a k R m g) (ask : Rule P ℚ)
    (rounds : ℕ) (w : World a k R m) (b : Bool) : Transcript P ℚ :=
  run ask (fun _ => oracle layout w b) rounds

def coreAsk (layout : P → LayoutCell a k R m g) (ask : Rule P ℚ) :=
  (code layout).compile (Dedup.normalized ask)

def restore (layout : P → LayoutCell a k R m g) (ask : Rule P ℚ) (rounds : ℕ)
    (h : Transcript (Slot a k m R) ℚ) :=
  Dedup.decode ask rounds ((code layout).replay (Dedup.normalized ask) h)

/-- On each fixed input and tape, normalization, phase decoding and
public padding preserve the original transcript and charge exactly its
number of distinct physical entries. -/
theorem transfer (layout : P → LayoutCell a k R m g) (ask : Rule P ℚ) (rounds : ℕ)
    (w : World a k R m) (b : Bool) :
    let h := run (coreAsk layout ask) (fun _ => actual w b) rounds
    restore layout ask rounds h = history layout ask rounds w b ∧
      queryCount h = distinctQueries (history layout ask rounds w b) := by
  obtain ⟨hr,hc⟩ := PhysicalReplay.exact layout w b (Dedup.normalized ask) rounds
  exact ⟨(congrArg (Dedup.decode ask rounds) hr).trans
    (Dedup.replay ask rounds (oracle layout w b)),
    hc.trans (Dedup.exact_purchases ask rounds (oracle layout w b))⟩

theorem expected_physical_purchases [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (layout : P → LayoutCell a k R m g) (ask : Ω → Rule P ℚ)
    (output : Ω → Transcript P ℚ → ℝ) (rounds cap : ℕ)
    (early : rounds ≤ 2^a*(k+1)) (hc : 0 < cap) (hR : 0 < R) (hm : 2 ≤ m)
    (rate : (cap:ℝ)/((R:ℝ)*m) < 1/6) (s : ℝ)
    (gap : 2*s < 1/(2*((denominator a (2^a*(k+1)) : ℝ)+g)))
    (S : Bool → World a k R m → Set Ω)
    (meas : ∀ b w, MeasurableSet (S b w))
    (win : ∀ b w, (2:ℝ)/3 ≤ μ.real (S b w))
    (correct : ∀ b w ω, ω ∈ S b w →
      |output ω (history layout (ask ω) rounds w b) - (value a k g b : ℝ)| ≤ s)
    (costMeas : ∀ b w, MeasurableSet {ω | distinctQueries (history layout (ask ω) rounds w b) ≤ cap})
    (costInt : ∀ b w, Integrable (fun ω =>
      (distinctQueries (history layout (ask ω) rounds w b) : ℝ)) μ) :
    ∃ b w, HiddenPath.HasValue (physical w b g) (value a k g b) ∧
      (cap:ℝ)/12 < ∫ ω, (distinctQueries (history layout (ask ω) rounds w b) : ℝ) ∂μ := by
  let A := fun ω => coreAsk layout (ask ω)
  let D := fun ω h => output ω (restore layout (ask ω) rounds h)
  have est (b : Bool) (w : World a k R m) (ω : Ω) :
      (fixedInput A D rounds w).estimate b ω = output ω (history layout (ask ω) rounds w b) :=
    congrArg (output ω) (transfer layout (ask ω) rounds w b).1
  have pay (b : Bool) (w : World a k R m) (ω : Ω) :
      cost (fixedInput A D rounds w) b ω = distinctQueries (history layout (ask ω) rounds w b) :=
    (transfer layout (ask ω) rounds w b).2
  have sep : 2*s < (value a k g true : ℝ) - (value a k g false : ℝ) := by
    simpa [value] using gap
  obtain ⟨b,w,h⟩ := expected_cost_witness μ A D rounds cap early hc hR (by omega) rate
    (fun b => (value a k g b : ℝ)) s sep S meas win
    (fun b w ω h => (est b w ω).symm ▸ correct b w ω h)
    (fun b w => by simpa only [pay] using costMeas b w)
    (fun b w => by simpa only [pay] using costInt b w)
  refine ⟨b,w,?_,by simpa only [pay] using h⟩
  have vals := physical_values hm w g
  cases b with
  | false => exact vals.1
  | true => exact vals.2

abbrev PhysicalRow (a k R g : ℕ) := (Option (CoreRow a k R) ⊕ Fin g) × Bool
abbrev PhysicalCol (a k m g : ℕ) := (CoreCol a k m ⊕ Fin g) × Bool

def square {n : ℕ} (row : Fin n → PhysicalRow a k R g) (col : Fin n → PhysicalCol a k m g)
    (w : World a k R m) (b : Bool) (i j : Fin n) : ℚ := physical w b g (row i) (col j)

theorem square_value {n : ℕ} (row : Fin n → PhysicalRow a k R g)
    (col : Fin n → PhysicalCol a k m g)
    (hr : Function.Surjective row) (hc : Function.Surjective col) (hm : 2 ≤ m)
    (w : World a k R m) (b : Bool) :
    HiddenPath.HasValue (square row col w b) (value a k g b) := by
  apply surjective_value _ _ _ hr hc
  cases b with
  | false => exact (physical_values hm w g).1
  | true => exact (physical_values hm w g).2

/-- The selected hard input is an actual n-by-n binary matrix. The
algorithm sees arbitrary coordinates in its square layout and pays only
for distinct physical coordinates over the entire run. -/
theorem square_expected {n : ℕ} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (row : Fin n → PhysicalRow a k R g) (col : Fin n → PhysicalCol a k m g)
    (ronto : Function.Surjective row) (conto : Function.Surjective col)
    (ask : Ω → Rule (Fin n × Fin n) ℚ) (out : Ω → Transcript (Fin n × Fin n) ℚ → ℝ)
    (rounds cap : ℕ) (early : rounds ≤ 2^a*(k+1)) (hc : 0 < cap) (hR : 0 < R) (hm : 2 ≤ m)
    (rate : (cap:ℝ)/((R:ℝ)*m) < 1/6) (s : ℝ)
    (gap : 2*s < 1/(2*((denominator a (2^a*(k+1)) : ℝ)+g)))
    (S : Bool → World a k R m → Set Ω)
    (meas : ∀ b w, MeasurableSet (S b w)) (win : ∀ b w, (2:ℝ)/3 ≤ μ.real (S b w))
    (correct : ∀ b w ω, ω ∈ S b w →
      |out ω (run (ask ω) (fun _ q => square row col w b q.1 q.2) rounds)
        - (value a k g b : ℝ)| ≤ s)
    (costMeas : ∀ b w, MeasurableSet {ω | distinctQueries
      (run (ask ω) (fun _ q => square row col w b q.1 q.2) rounds) ≤ cap})
    (costInt : ∀ b w, Integrable (fun ω => (distinctQueries
      (run (ask ω) (fun _ q => square row col w b q.1 q.2) rounds) : ℝ)) μ) :
    ∃ b w, (∀ i j, square row col w b i j = 0 ∨ square row col w b i j = 1) ∧
      HiddenPath.HasValue (square row col w b) (value a k g b) ∧
      (cap:ℝ)/12 < ∫ ω, (distinctQueries
        (run (ask ω) (fun _ q => square row col w b q.1 q.2) rounds) : ℝ) ∂μ := by
  let layout (q : Fin n × Fin n) := (row q.1,col q.2)
  obtain ⟨b,w,_,expensive⟩ := expected_physical_purchases μ layout ask out rounds cap early hc hR hm
    rate s gap S meas win correct costMeas costInt
  exact ⟨b,w,(fun i j => physical_binary w b g (row i) (col j)),
    square_value row col ronto conto hm w b,expensive⟩

end
end Endpoint14.PhysicalLower
