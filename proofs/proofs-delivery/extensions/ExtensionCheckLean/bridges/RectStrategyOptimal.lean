import ExtensionCheck.RectStrategyLimit
import RectOneBatchOriginal
import RectOneBatchBudget

/-! K.3: the strategy-only and simultaneous tasks, both input promises, and
the infimum over arbitrary randomized history-based one-batch rules. -/
namespace Paper01.ExtensionCheck.RectStrategyOptimal
open MeasureTheory Adaptive Upper Upper.IntervalSolver
open RectOneBatchOriginal
open RectOneBatchBudget (Feasible Task Promise)
open Filter
open scoped Topology
noncomputable section

/-- Use the measurable success event for the actual task. A joint guarantee
thus applies without imposing measurability on either marginal success event. -/
theorem strategy_lower_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m] [NeZero n]
    (ask : Ω → Rule (Cell m n) ℚ) (t : ℕ) (ht : t ≤ 1) (p s q : ℝ) (hs : s < 1)
    (row : Ω → Transcript (Cell m n) ℚ → Mix (Fin m))
    (col : Ω → Transcript (Cell m n) ℚ → Mix (Fin n))
    (E : Matrix m n → Set Ω)
    (hi : Integrable (fun w => (((addresses (ask w) t).toFinset.card) : ℝ)) μ)
    (hq : ∫ w, (((addresses (ask w) t).toFinset.card) : ℝ) ∂μ ≤ q)
    (win : ∀ A, (∀ r c, A r c = 0 ∨ A r c = 1) →
      MeasurableSet (E A) ∧ p ≤ μ.real (E A) ∧ ∀ w ∈ E A,
        fullGap (fun r c => (A r c : ℝ)) (row w (record (ask w) A t))
          (col w (record (ask w) A t)) ≤ s) :
    p * ((m:ℝ)*n) ≤ (m:ℝ)*⌊1/(1-s)⌋₊ + q := by
  classical
  let event (z : Cell m n) := E (hidden false z.1 z.2)
  have pf (z : Cell m n) := win _ (binary false z.1 z.2)
  have h := average μ p event (fun z => (pf z).1) (fun z => (pf z).2.1) _ hi hq
    (base := (m:ℝ)*⌊1/(1-s)⌋₊) (by
      intro w
      apply RectOneBatchOriginal.count _ (fun z => w ∈ event z)
        (fun i => col w (record (ask w) (hidden true i 0) t)) (by linarith)
      intro z hz he
      have hg := heavy z.1 z.2 _ _ s ((pf z).2.2 w he)
      change _ ≤ (col w (record (ask w) (hidden false z.1 z.2) t)).val z.2 at hg
      rwa [missed ht (ask w) z.1 z.2 0 (by simpa using hz)] at hg)
  simpa [Cell,Fintype.card_prod] using h

/-- The hard binary family fits both the binary promise and the unrestricted
bounded rational promise. A joint-success report always supplies a good pair. -/
theorem feasible_lower (D : Promise) (T : Task) (hT : T = .strategy ∨ T = .joint)
    {m n : ℕ} [NeZero m] [NeZero n] {p s q : ℝ} (hs : s < 1)
    (h : Feasible D T m n p s q) :
    p * ((m:ℝ)*n) ≤ (m:ℝ)*⌊1/(1-s)⌋₊ + q := by
  obtain ⟨Ω, ms, μ, hμ, ask, out, t, ht, hi, hq, win⟩ := h
  let _ := ms
  let _ := hμ
  apply strategy_lower_event μ ask t ht p s q hs (fun w h => (out w h).row)
    (fun w h => (out w h).col) (fun A => RectOneBatchBudget.event T A s ask out t) hi hq
  intro A hA
  obtain ⟨hmeas,hwin⟩ := win A (RectOneBatchBudget.binary_allowed D A hA)
  refine ⟨hmeas,hwin,?_⟩
  intro w hw
  rcases hT with rfl | rfl
  · exact hw
  · exact hw.2

open RectOneBatchBudget (budgets optimum)

/-- Uniform precision ceiling below one. Only the number of columns needs
to diverge for this orientation of the hidden-row, punctured-column family. -/
theorem limit (D : Promise) (T : Task) (hT : T = .strategy ∨ T = .joint)
    (m n : ℕ → ℕ) [∀ t, NeZero (m t)] [∀ t, NeZero (n t)] (hn : Tendsto n atTop atTop)
    (p : unitInterval) (s : ℕ → ℝ) (s₀ : ℝ) (hs₀ : s₀ < 1)
    (hlo : ∀ᶠ t in atTop, 0 ≤ s t) (hhi : ∀ᶠ t in atTop, s t ≤ s₀) :
    Tendsto (fun t => optimum D T (m t) (n t) p (s t) / ((m t:ℝ)*n t)) atTop (𝓝 (p:ℝ)) := by
  apply RectStrategyLimit.optimal_limit m n s p s₀
    (fun t => budgets D T (m t) (n t) p (s t))
    (Eventually.of_forall (fun t => Nat.pos_of_ne_zero (NeZero.ne (m t)))) hn hhi hs₀
  · filter_upwards [hhi] with t hst
    exact fun q hq => feasible_lower D T hT (hst.trans_lt hs₀) hq
  · filter_upwards [hlo] with t hst
    exact RectOneBatchBudget.full_read D T (m t) (n t) p (s t) hst

theorem fixed (D : Promise) (T : Task) (hT : T = .strategy ∨ T = .joint)
    (m n : ℕ → ℕ) [∀ t, NeZero (m t)] [∀ t, NeZero (n t)] (hn : Tendsto n atTop atTop)
    (p : unitInterval) (s : ℝ) (hlo : 0 ≤ s) (hhi : s < 1) :
    Tendsto (fun t => optimum D T (m t) (n t) p s / ((m t:ℝ)*n t)) atTop (𝓝 (p:ℝ)) :=
  limit D T hT m n hn p (fun _ => s) s hhi
    (Eventually.of_forall fun _ => hlo) (Eventually.of_forall fun _ => le_rfl)

theorem vanishing (D : Promise) (T : Task) (hT : T = .strategy ∨ T = .joint)
    (m n : ℕ → ℕ) [∀ t, NeZero (m t)] [∀ t, NeZero (n t)] (hn : Tendsto n atTop atTop)
    (p : unitInterval) (s : ℕ → ℝ) (hlo : ∀ᶠ t in atTop, 0 ≤ s t)
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun t => optimum D T (m t) (n t) p (s t) / ((m t:ℝ)*n t)) atTop (𝓝 (p:ℝ)) :=
  limit D T hT m n hn p s (1/2) (by norm_num) hlo
    ((hs.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono (fun _ h => h.le))

#print axioms feasible_lower
#print axioms fixed
#print axioms vanishing
end
end Paper01.ExtensionCheck.RectStrategyOptimal



