import RectValueOptimal
import RectStrategyOptimal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! The three tasks in Appendix K.3, in a single model of optimal expected
entry costs. All input matrices use the same private-tape rule. -/
namespace Paper01.ExtensionCheck.RectOneBatchMain
open RectOneBatchBudget Filter
open scoped Topology
noncomputable section

theorem all_tasks (D : Promise) (T : Task) (p : unitInterval) (N M : ℕ → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] (s : ℕ → ℝ)
    (hN : Tendsto N atTop atTop) (hM : Tendsto M atTop atTop)
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ i, 0 ≤ s i) :
    Tendsto (fun i => optimum D T (N i) (M i) p (s i) / ((N i:ℝ)*M i)) atTop (𝓝 (p:ℝ)) := by
  cases T with
  | value => exact RectValueOptimal.vanishing D p N M s hN hM hs hs0
  | strategy => exact RectStrategyOptimal.vanishing D _ (Or.inl rfl) N M hM p s (Eventually.of_forall hs0) hs
  | joint => exact RectStrategyOptimal.vanishing D _ (Or.inr rfl) N M hM p s (Eventually.of_forall hs0) hs

/-- At inverse-logarithmic accuracy and short side asymptotic to L log³ N,
the cost normalized by N log³ N tends to pL. -/
theorem logarithmic (D : Promise) (T : Task) (p : unitInterval) (N M : ℕ → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] (L : ℝ) (hL : 0<L)
    (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => (M i : ℝ)/(Real.log (N i:ℝ))^3) atTop (𝓝 L)) :
    Tendsto (fun i => optimum D T (N i) (M i) p (1/Real.log (N i:ℝ)) /
      ((N i:ℝ)*(Real.log (N i:ℝ))^3)) atTop (𝓝 ((p:ℝ)*L)) := by
  have logtop : Tendsto (fun i => Real.log (N i:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
  have cube : Tendsto (fun i => (Real.log (N i:ℝ))^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp logtop
  have hMt : Tendsto M atTop atTop := tendsto_natCast_atTop_iff.mp (Tendsto.num cube hL hM)
  have hs : Tendsto (fun i => 1/Real.log (N i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logtop
  have pos (i : ℕ) : 0 ≤ 1/Real.log (N i:ℝ) := by
    apply div_nonneg zero_le_one (Real.log_nonneg _)
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N i))
  have h := (all_tasks D T p N M _ hN hMt hs pos).mul hM
  apply h.congr'
  filter_upwards [logtop.eventually_gt_atTop 0] with i hi
  have neN : (N i : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (N i)
  have neM : (M i : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (M i)
  field_simp [neN,neM,ne_of_gt hi]

#print axioms all_tasks
#print axioms logarithmic
end
end Paper01.ExtensionCheck.RectOneBatchMain
