import EarlyPublic
import ZeroPublicMeas

/-! Measurable addresses and actual costs of the original stopped protocol
for any per-event confidence parameter. -/
namespace Paper01.Upper.EarlyPublic
open MeasureTheory CausalCompiler Paper01.Adaptive Finset GroupedQueryUpper StageBudget GroupedParameters
noncomputable section

theorem plan_event {n : ℕ} [NeZero n] (a s ξ : ℝ) (hs : 0<s) (A : MatrixBoard n) (t : ℕ)
    (B : List (Fin n × Fin n) → Prop) :
    MeasurableSet {w : Seeds s hs | B (plan a s ξ hs w A t)} :=
  ZeroPublicMeas.plan_event (EarlyPublicStage.plan a ξ) (fun j => 3*steps a (tolerance j))
    (EarlyPublicStage.draw a ξ) (EarlyPublicStage.advance a ξ) A
    (fun j x p D => EarlyPublicStage.stage_plan_measurable a ξ j x A p D)
    (fun j x u => (GroupedPrivateMain.stage_atom (realBoard A) a ξ j (DenseOuter.mid x) u).1)
    (stages s hs) 0 (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n))) t B

theorem cost_measurable {n : ℕ} [NeZero n] (hn : 1<n) (a s ξ : ℝ) (hs : 0<s)
    (A : MatrixBoard n) (t : ℕ) (ht : t ≤ length n a s hs) :
    Measurable (fun w : Seeds s hs => queryCount (run (ask a s ξ hs w) (fun _ => A) t)) := by
  have eq (w : Seeds s hs) : queryCount (run (ask a s ξ hs w) (fun _ => A) t) =
      (CachedCompiler.seen (plan a s ξ hs w) A t).card := by
    have h := CachedCompiler.cached_causal (plan_causal hn a s ξ hs w)
    have pref : Causal (fun _ => True) (CachedCompiler.cached (plan a s ξ hs w))
        (fun _ => ()) t :=
      ⟨fun X Y hx hy j hj => h.next X Y hx hy j (hj.trans_le ht),fun _ _ _ _ _ => rfl⟩
    exact (compiled_cost pref A trivial).trans (CachedCompiler.cached_count (plan a s ξ hs w) A t)
  simp only [eq]
  exact ZeroPublicMeas.seen_measurable (fun w => plan a s ξ hs w) A t
    (fun j _ => plan_event a s ξ hs A j)

#print axioms plan_event
#print axioms cost_measurable
end
end Paper01.Upper.EarlyPublic
