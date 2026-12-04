import GapMaskGuard

/-! The one-batch local lower bound survives disclosure of both the
entire common exterior and the exact global game value. -/
open MeasureTheory
namespace Paper01.GapMaskGuardMain
open Adaptive Finset BinaryReduction.FrontTwoBatch FrontHistLocal
open GapMaskLocalValueMain GapMaskGuard
open scoped Classical
noncomputable section
variable {n H : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def promised (L : Layout n H) (r : Fin n) (A : Board n) : Prop :=
  (∀ a, A a = 0 ∨ A a = 1) ∧ Upper.IntervalSolver.gameValue (mat A) = 1 ∧
    ∀ a, a ∉ wing L → A a = guard r (GapMaskLocalValueBoard.background (L.Q (Fin.last H))) a

/-- Algorithms can use the value-one promise in both their query rule and
their decoder. Even under that promise, interpreting one fixed pool as a
local game to the stated precision requires a constant fraction of a wing. -/
theorem expected (L : Layout n H) (r : Fin n) (hr : r ∉ L.P (Fin.last H))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : ℝ) (sep : 2*η < beta L*(1-beta L))
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (works : ∀ A : Board n, promised L r A →
      MeasurableSet (success L η ask out A) ∧
        (2/3:ℝ) ≤ μ.real (success L η ask out A))
    (cost : Ω → ℝ) (integrable : Integrable cost μ)
    (charged : ∀ ω, ((ask ω 0 []).length : ℝ) ≤ cost ω) :
    (wingSize L : ℝ)/3 ≤ ∫ ω, cost ω ∂μ := by
  let S := L.Q (Fin.last H)
  let W := wing L
  let key : W ↪ Cell n := ⟨Subtype.val,Subtype.val_injective⟩
  have loc (z : W) : z.val.1 ∈ L.P 0 ∧ z.val.2 ∉ S := by
    simpa [W,wing,S] using z.property
  let A (z : W) := guardWeak S r z.val.1 z.val.2
  let B (z : W) := guardStrong S r z.val.1
  have wa (z : W) := works (A z) (by
    refine ⟨guard_binary r _ (GapMaskLocalValueBoard.weak_binary _ _ _),global_weak ..,?_⟩
    intro a ha
    apply public_weak (L.P 0) S r (loc z).1 (loc z).2 a
    simpa [wing,S] using ha)
  have wb (z : W) := works (B z) (by
    refine ⟨guard_binary r _ (GapMaskLocalValueBoard.strong_binary _ _),global_strong ..,?_⟩
    intro a ha
    apply public_strong (L.P 0) S r (loc z).1 a
    simpa [wing,S] using ha)
  have va (z : W) : value L (A z) = 1-beta L+(beta L)^2 :=
    local_weak L hr (loc z).1 (loc z).2
  have vb (z : W) : value L (B z) = 1 := local_strong L r (loc z).1
  have bound := GapMaskLocalValueCount.envelope μ key A B
    (fun z a ne => agree_off S r z.val.1 z.val.2 ne)
    (fun z => value L (A z)) (fun z => value L (B z)) η
    (fun z => by rw [va,vb]; nlinarith only [sep])
    ask out (fun z => (wa z).1) (fun z => (wb z).1)
    (fun z => (wa z).2) (fun z => (wb z).2) cost integrable charged
  simpa [W,wing_card] using bound

#print axioms expected
end
end Paper01.GapMaskGuardMain
