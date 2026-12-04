import Endpoint14.Coupling
import Endpoint14.Delayed

/-! Arbitrary private randomness on the concrete placed dictionary boards.
The rule and decoder depend on the private tape only. The two ways of fixing
one coordinate of the tape-by-input experiment have identical real runs. -/
namespace Endpoint14.Randomized

open Paper01.Adaptive MeasureTheory PrefixCount AddressBridge TreeWeights TreeDual Coupling
open scoped Classical BigOperators

noncomputable section

variable {a k R m : ℕ} {Ω : Type*}

local instance (priority := high) : DecidableEq (Index a k) :=
  fun x y => Classical.propDecidable (x = y)

abbrev Ask (Ω : Type*) (a k m R : ℕ) := Ω → Rule (Slot a k m R) ℚ
abbrev Decode (Ω : Type*) (a k m R : ℕ) := Ω → Transcript (Slot a k m R) ℚ → ℝ

def fixedInput (ask : Ask Ω a k m R) (decode : Decode Ω a k m R) (rounds : ℕ)
    (w : World a k R m) : Experiment (Slot a k m R) ℚ Ω where
  ask := ask
  output := decode
  rounds := rounds
  sim := fun _ => Delayed.sim w
  oracle := fun b _ => actual w b

def fixedTape (ask : Ask Ω a k m R) (decode : Decode Ω a k m R) (rounds : ℕ)
    (ω : Ω) : Experiment (Slot a k m R) ℚ (World a k R m) where
  ask := fun _ => ask ω
  output := fun _ => decode ω
  rounds := rounds
  sim := Delayed.sim
  oracle := fun b w => actual w b

/-- Cost and successful estimates concern the real input oracles. Retaining
affordable tapes and averaging the concrete conflict bound produces one
true input with expected cost greater than cap/12. -/
theorem expected_cost_witness [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ask Ω a k m R) (decode : Decode Ω a k m R) (rounds cap : ℕ)
    (early : rounds ≤ 2^a*(k+1)) (hc : 0 < cap) (hR : 0 < R) (hm : 0 < m)
    (rate : (cap:ℝ)/((R:ℝ)*m) < 1/6)
    (v : Bool → ℝ) (s : ℝ) (gap : 2*s < v true - v false)
    (S : Bool → World a k R m → Set Ω)
    (meas : ∀ b w, MeasurableSet (S b w))
    (win : ∀ b w, (2:ℝ)/3 ≤ μ.real (S b w))
    (correct : ∀ b w ω, ω ∈ S b w →
      |(fixedInput ask decode rounds w).estimate b ω - v b| ≤ s)
    (costMeas : ∀ b w, MeasurableSet {ω | cost (fixedInput ask decode rounds w) b ω ≤ cap})
    (costInt : ∀ b w, Integrable (fun ω => (cost (fixedInput ask decode rounds w) b ω : ℝ)) μ) :
    ∃ b w, (cap:ℝ)/12 < ∫ ω, (cost (fixedInput ask decode rounds w) b ω : ℝ) ∂μ := by
  classical
  have : Nonempty (World a k R m) := ⟨fun j => match j with
    | .inl _ => (⟨0,hR⟩ : Fin R)
    | .inr _ => (⟨0,hm⟩ : Fin m)⟩
  by_contra! low
  have retained (b : Bool) (w : World a k R m) :=
    retain_seven_twelfths μ (fixedInput ask decode rounds w) b (v b) s cap hc
      (S b w) (meas b w) (win b w) (correct b w) (costMeas b w) (costInt b w) (low b w)
  choose K measurable retainedWin retainedOK using retained
  let E (ω : Ω) := truncate (fixedTape ask decode rounds ω) cap
  have correctK (b : Bool) (w : World a k R m) (ω : Ω) (h : ω ∈ K b w) :
      |(E ω).estimate b w-v b| ≤ s := retainedOK b w ω h
  have hrm : 0 < (R:ℝ)*m := by exact_mod_cast Nat.mul_pos hR hm
  have conflicts (ω : Ω) : (∑ w : World a k R m, flag ((E ω).bad w)) ≤
      (Fintype.card (World a k R m):ℝ) * ((cap:ℝ)/((R:ℝ)*m)) := by
    let P : World a k R m → Prop := (E ω).bad
    have count : (Finset.univ.filter P).card * (R*m) ≤ Fintype.card (World a k R m)*cap :=
      Delayed.capped_conflicts (ask ω) cap rounds early
    have countReal : (∑ w : World a k R m, flag ((E ω).bad w)) =
        ((Finset.univ.filter P).card : ℝ) := by
      change (∑ w : World a k R m, flag (P w)) = _
      simp [flag]
    rw [countReal, ← mul_div_assoc]
    apply (le_div_iff₀ hrm).mpr
    exact_mod_cast count
  have impossible := average_over_tapes μ E v s gap (7/12) ((cap:ℝ)/((R:ℝ)*m)) K
    measurable retainedWin correctK conflicts
  linarith

def logicalValue (a k : ℕ) (b : Bool) : ℚ :=
  if b then 1/(denominator a (2^a*(k+1)) : ℚ) else 0

theorem actual_has_value (hm : 2 ≤ m) (w : World a k R m) (b : Bool) :
    HiddenPath.HasValue (fun r c => actual w b (r,c)) (logicalValue a k b) := by
  have vals := placed_dictionary_core_values hm (secret w) (placement (fun t => w (.inl t)))
  cases b with
  | false => exact vals.1
  | true => exact vals.2

/-- The gap and success guarantee here are the actual logical matrix
values. Together with actual_has_value, this is a lower bound for
estimating the signed tree games with tolerance s. -/
theorem logical_expected_cost [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ask Ω a k m R) (decode : Decode Ω a k m R) (rounds cap : ℕ)
    (early : rounds ≤ 2^a*(k+1)) (hc : 0 < cap) (hR : 0 < R) (hm : 2 ≤ m)
    (rate : (cap:ℝ)/((R:ℝ)*m) < 1/6) (s : ℝ)
    (gap : 2*s < 1/(denominator a (2^a*(k+1)) : ℝ))
    (S : Bool → World a k R m → Set Ω)
    (meas : ∀ b w, MeasurableSet (S b w)) (win : ∀ b w, (2:ℝ)/3 ≤ μ.real (S b w))
    (correct : ∀ b w ω, ω ∈ S b w →
      |(fixedInput ask decode rounds w).estimate b ω - (logicalValue a k b:ℝ)| ≤ s)
    (costMeas : ∀ b w, MeasurableSet {ω | cost (fixedInput ask decode rounds w) b ω ≤ cap})
    (costInt : ∀ b w, Integrable (fun ω => (cost (fixedInput ask decode rounds w) b ω : ℝ)) μ) :
    ∃ b w, HiddenPath.HasValue (fun r c => actual w b (r,c)) (logicalValue a k b) ∧
      (cap:ℝ)/12 < ∫ ω, (cost (fixedInput ask decode rounds w) b ω : ℝ) ∂μ := by
  have sep : 2*s < (logicalValue a k true : ℝ) - (logicalValue a k false : ℝ) := by
    simpa [logicalValue] using gap
  obtain ⟨b,w,h⟩ := expected_cost_witness μ ask decode rounds cap early hc hR (by omega) rate
    (fun b => (logicalValue a k b : ℝ)) s sep S meas win correct costMeas costInt
  exact ⟨b,w,actual_has_value hm w b,h⟩

end
end Endpoint14.Randomized
