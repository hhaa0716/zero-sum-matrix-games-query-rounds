import EarlyPublicStage
import GroupedFinalRates
import SeededStages

/-! At every threshold this protocol uses the first infeasible restricted
LP, or aborts as soon as a row reaches its marking limit. No further entries
are fetched for a stopped threshold. Its one preassigned seed determines
all stage draws; the next midpoint is computed from the returned reply. -/
namespace Paper01.Upper.EarlyPublic
open Finset MeasureTheory Paper01.Adaptive CausalCompiler StageBudget GroupedParameters
open GroupedQueryUpper
open scoped Classical
noncomputable section

private def start (n : ℕ) [NeZero n] : DenseOuter.State n :=
  some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n))

def plan {n : ℕ} [NeZero n] (a s ξ : ℝ) (hs : 0 < s) (w : Seeds s hs) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  SeededStages.plan (EarlyPublicStage.plan a ξ) (fun j => 3*steps a (tolerance j))
    (EarlyPublicStage.draw a ξ) (EarlyPublicStage.advance a ξ) (stages s hs) 0 (start n) w

theorem plan_causal {n : ℕ} [NeZero n] (hn : 1<n) (a s ξ : ℝ) (hs : 0<s) (w : Seeds s hs) :
    Causal (fun _ => True) (plan (n:=n) a s ξ hs w)
      (fun A => EarlyPublicProbability.outcome (realBoard A) a s ξ hs w) (length n a s hs) := by
  have h := SeededStages.causal (fun _ => True) (EarlyPublicStage.plan (n:=n) a ξ)
    (fun j => 3*steps a (tolerance j)) (EarlyPublicStage.draw a ξ)
    (EarlyPublicStage.advance a ξ) (EarlyPublicStage.causal a ξ) (stages s hs) 0 (start n) w
  have heq : (fun A : MatrixBoard n => VaryingSeed.run (EarlyPublicStage.draw a ξ A)
      (EarlyPublicStage.advance a ξ A) (stages s hs) 0 (start n) w) =
      (fun A => EarlyPublicProbability.outcome (realBoard A) a s ξ hs w) := by rfl
  rw [heq] at h
  simpa only [SeededStages.span_eq, zero_add, length, if_neg (by omega : n≠1), plan] using h

theorem plan_cost {n : ℕ} [NeZero n] (hn : 1<n) (a s ξ : ℝ) (hs : 0<s)
    (hξ : 0<ξ) (hξ1 : ξ<1) (w : Seeds s hs) (A : MatrixBoard n) :
    ∑ t ∈ range (length n a s hs), (plan a s ξ hs w A t).length ≤
      ∑ j ∈ range (stages s hs), DenseSchedule.queryStage n (H a) a (κ a) ξ j := by
  have h := SeededStages.raw_bound (fun _ => True) (EarlyPublicStage.plan a ξ)
    (fun j => 3*steps a (tolerance j)) (DenseSchedule.queryStage n (H a) a (κ a) ξ)
    (EarlyPublicStage.draw a ξ) (EarlyPublicStage.advance a ξ)
    (fun j x z D _ => EarlyPublicStage.cost a ξ hξ hξ1 j x z D)
    (stages s hs) 0 (start n) w A trivial
  simpa only [length, if_neg (by omega : n≠1), SeededStages.span_eq, zero_add, plan] using h

/-- The physical rule obtains each newly requested entry once. -/
def ask {n : ℕ} [NeZero n] (a s ξ : ℝ) (hs : 0<s) (w : Seeds s hs) : Rule (Fin n × Fin n) ℚ :=
  queryRule (fun _ => True) (CachedCompiler.cached (plan a s ξ hs w))

def decode {n : ℕ} [NeZero n] (a s ξ : ℝ) (hs : 0<s) (w : Seeds s hs) :
    Transcript (Fin n × Fin n) ℚ → DenseOuter.State n :=
  readOutput none (fun _ => True) (CachedCompiler.cached (plan a s ξ hs w))
    (fun A => EarlyPublicProbability.outcome (realBoard A) a s ξ hs w) (length n a s hs)

/-- Every prefix, including the prefix at which a restricted LP first
fails, contains exactly the requested new cells and their answers. -/
theorem history_run {n : ℕ} [NeZero n] (hn : 1<n) (a s ξ : ℝ) (hs : 0<s)
    (w : Seeds s hs) (A : MatrixBoard n) (t : ℕ) (ht : t≤length n a s hs) :
    run (ask a s ξ hs w) (fun _ => A) t =
      rounds (CachedCompiler.cached (plan a s ξ hs w)) A t :=
  compiled_rounds (CachedCompiler.cached_causal (plan_causal hn a s ξ hs w)) A trivial ht

theorem decodes_stopped {n : ℕ} [NeZero n] (hn : 1<n) (a s ξ : ℝ) (hs : 0<s)
    (w : Seeds s hs) (A : MatrixBoard n) :
    decode a s ξ hs w (run (ask a s ξ hs w) (fun _ => A) (length n a s hs)) =
      EarlyPublicProbability.outcome (realBoard A) a s ξ hs w :=
  compiled_output (CachedCompiler.cached_causal (plan_causal hn a s ξ hs w)) A trivial none

/-- Along every realized history in dimension at least two, the returned
bracket is exactly the result of the early-stopping run on that same seed. -/
theorem realized {n : ℕ} [NeZero n] (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1) :
    ∃ (ask : Seeds s hs → Rule (Fin n × Fin n) ℚ)
      (out : Seeds s hs → Transcript (Fin n × Fin n) ℚ → DenseOuter.State n),
      ∀ A : MatrixBoard n, (∀ i j, realBoard A i j ∈ Set.Icc (0:ℝ) 1) →
        let tr := fun w => run (ask w) (fun _ => A) (length n a s hs)
        (∀ w, 1<n → out w (tr w) = EarlyPublicProbability.outcome (realBoard A) a s (allowance a s) hs w) ∧
        (∀ w, queryCount (tr w) ≤ min (n^2) (budget n a s hs)) ∧
        MeasurableSet {w | correct A s (out w (tr w))} ∧
        5/6 ≤ (coinLaw s hs).real {w | correct A s (out w (tr w))} := by
  by_cases single : n=1
  · obtain ⟨ask,out,h⟩ := GroupedQueryUpper.public_solver (n:=n) a s ha hs hs1
    exact ⟨ask,out,fun A hA => ⟨fun _ hn => by omega,h A hA⟩⟩
  · have hn : 1<n := by have h := NeZero.pos n; omega
    let ξ := allowance a s
    obtain ⟨hξ,hξ1⟩ := allowance_range a hs hs1
    refine ⟨ask a s ξ hs, decode a s ξ hs, ?_⟩
    intro A hA tr
    have same (w : Seeds s hs) : decode a s ξ hs w (tr w) =
        EarlyPublicProbability.outcome (realBoard A) a s ξ hs w := decodes_stopped hn a s ξ hs w A
    refine ⟨fun w _ => same w, fun w => ?_,?_⟩
    · have hc := CachedCompiler.cached_causal (plan_causal hn a s ξ hs w)
      change queryCount (run (queryRule _ _) (fun _ => A) _) ≤ _
      rw [compiled_cost hc A trivial]
      apply le_min
      · rw [CachedCompiler.cached_count]
        simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] using
          (card_le_univ (CachedCompiler.seen (plan a s ξ hs w) A (length n a s hs)))
      · apply le_trans (sum_le_sum (fun t _ => CachedCompiler.cached_batch_le (plan a s ξ hs w) A t))
        simpa only [budget, if_neg single] using plan_cost hn a s ξ hs hξ hξ1 w A
    · simpa only [same, correct, ξ, coinLaw, GroupedPrivateMain.tapeLaw] using
        EarlyPublicProbability.success_probability hn (realBoard A) hA a s ha hs hs1

/-- A uniform upper bound for the manuscript's early-stopping implementation.
The same private draw, read history, and output witness both accuracy claims. -/
theorem query_upper (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧
    ∀ (n : ℕ) (hn : 0<n) (s : ℝ) (hs : 0<s), s<1 →
      let _ : NeZero n := ⟨hn.ne'⟩
      ∃ (T : ℕ) (ask : Seeds s hs → Rule (Fin n × Fin n) ℚ)
        (out : Seeds s hs → Transcript (Fin n × Fin n) ℚ → DenseOuter.State n),
        (T:ℝ) ≤ C/Real.sqrt s ∧
        ∀ A : MatrixBoard n, (∀ i j, realBoard A i j ∈ Set.Icc (0:ℝ) 1) →
          let tr := fun w => run (ask w) (fun _ => A) T
          (∀ w, 1<n → out w (tr w) = EarlyPublicProbability.outcome (realBoard A) a s (allowance a s) hs w) ∧
          (∀ w, (queryCount (tr w):ℝ) ≤ min ((n:ℝ)^2)
            (K * ((n:ℝ)^(1+a) * s^(-(7/2:ℝ)) * Real.log (2*(n:ℝ)/s)^2))) ∧
          MeasurableSet {w | GroupedFinalRates.wins A s (out w (tr w))} ∧
          5/6 ≤ (coinLaw s hs).real {w | GroupedFinalRates.wins A s (out w (tr w))} := by
  refine ⟨GroupedUniformRates.batchFactor a, GroupedUniformRates.queryFactor a,
    GroupedUniformRates.batch_factor_pos ha, lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro n hn s hs hs1
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ask,out,h⟩ := realized (n:=n) a s ha hs hs1
  refine ⟨length n a s hs,ask,out,GroupedUniformRates.batch_budget n a s ha hs hs1,?_⟩
  intro A hA
  dsimp only
  obtain ⟨equal,cost,meas,prob⟩ := h A hA
  refine ⟨equal,fun w => ?_, ?_, ?_⟩
  · have hm := GroupedUniformRates.entry_budget hn a s ha ha1 hs hs1
    exact (show
      ((queryCount (run (ask w) (fun _ => A) (length n a s hs)):ℕ):ℝ) ≤
        ((min (n^2) (budget n a s hs):ℕ):ℝ) by exact_mod_cast cost w).trans hm
  · simpa only [GroupedFinalRates.wins_iff] using meas
  · simpa only [GroupedFinalRates.wins_iff] using prob

#print axioms plan_causal
#print axioms history_run
#print axioms decodes_stopped
#print axioms query_upper
end
end Paper01.Upper.EarlyPublic
