import EarlyPublicMeasured
import ZeroPublicRisk
import ZeroPublicCausal
import ZeroPublicSchedule

/-! In dimension at least two this is the full public zero-error rule with
the manuscript's early exits, including the verifier and its optional
full-board fallback. Its actual cached transcript has a measurable charge. -/
namespace Paper01.Upper.ZeroPublicSolver
open Finset MeasureTheory Paper01.Adaptive CausalCompiler GroupedQueryUpper
open DenseOuter GroupedParameters StageBudget IntervalSolver LasVegasActual
open ZeroPublicRisk
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def wins (A : MatrixBoard n) (s : ℝ) (b : IntervalSolver.State (Fin n) (Fin n)) : Prop :=
  fullGap (realBoard A) b.row b.col ≤ s ∧ |midpoint b - gameValue (realBoard A)| ≤ s/2

def Guarantee (n : ℕ) [NeZero n] (a s : ℝ) (hs : 0<s) (T : ℕ)
    (ask : ZeroPublicRisk.Seeds s hs → Rule (Fin n × Fin n) ℚ)
    (out : ZeroPublicRisk.Seeds s hs → Transcript (Fin n × Fin n) ℚ → IntervalSolver.State (Fin n) (Fin n)) : Prop :=
  ∀ A : MatrixBoard n, (∀ i j, realBoard A i j ∈ Set.Icc (0:ℝ) 1) →
    let tr := fun p => run (ask p) (fun _ => A) T
    let count := fun p => queryCount (tr p)
    (∀ p, wins A s (out p (tr p))) ∧ Measurable count ∧ (∀ p, count p ≤ n^2) ∧
      (∫ p, (count p:ℝ) ∂law s hs) ≤ min ((n:ℝ)^2) (ZeroPublicScale.queryFactor a * GroupedUniformRates.scale n a s)

def horizon (n : ℕ) (a s : ℝ) (hs : 0<s) := length n a (s/2) (half_pos hs)+2

def plan (a s : ℝ) (hs : 0<s) (p : ZeroPublicRisk.Seeds s hs) : Plans (Fin n × Fin n) ℚ :=
  ZeroPublicCausal.plan (EarlyPublic.plan a (s/2) (adjusted n a s) (half_pos hs) p.1)
    (length n a (s/2) (half_pos hs)) (fun A => candidate (realBoard A) a s hs p.1) s
    (samplePositive (n:=n) s hs) (fun b => ZeroPublicSampler.sample (verifierCount n s) b p.2)

def answer (a s : ℝ) (hs : 0<s) (p : ZeroPublicRisk.Seeds s hs) (A : MatrixBoard n) :=
  ZeroPublicCausal.answer (fun B => candidate (realBoard B) a s hs p.1) s (samplePositive (n:=n) s hs)
    (fun b => ZeroPublicSampler.sample (verifierCount n s) b p.2) A

theorem causal (hn : 1<n) (a s : ℝ) (hs : 0<s) (p : ZeroPublicRisk.Seeds s hs) :
    Causal (fun _ => True) (plan (n:=n) a s hs p) (answer a s hs p) (horizon n a s hs) :=
  ZeroPublicCausal.plan_causal (EarlyPublic.plan_causal hn a (s/2) (adjusted n a s) (half_pos hs) p.1)
    s (samplePositive (n:=n) s hs) _

theorem coordinate (a s : ℝ) (hs : 0<s) (A : MatrixBoard n) (t : ℕ)
    (B : List (Fin n × Fin n) → Prop) :
    MeasurableSet {p : ZeroPublicRisk.Seeds s hs | B (plan a s hs p A t)} := by
  let T := length n a (s/2) (half_pos hs)
  by_cases h : t < T
  · have hm := EarlyPublic.plan_event a (s/2) (adjusted n a s) (half_pos hs) A t B
    simpa only [plan,ZeroPublicCausal.plan,appendPlan,if_pos h,T,Set.preimage_ofPred_eq] using measurable_fst hm
  · let f := candidate (realBoard A) a s hs
    let k := verifierCount n s
    let hk := samplePositive (n:=n) s hs
    let test (b : DenseOuter.State n) (z : unitInterval) := B
      (ZeroPublicCausal.checkPlan s hk b (ZeroPublicSampler.sample k b z).1 (ZeroPublicSampler.sample k b z).2 A (t-T))
    have m : MeasurableSet {p : ZeroPublicRisk.Seeds s hs | test (f p.1) p.2} :=
      ZeroPublicMeas.joint_event f (candidate_finite ..) (fun b => candidate_meas _ _ _ _ (·=b))
        test (fun b => ZeroPublicSampler.post_event b (fun ab => B (ZeroPublicCausal.checkPlan s hk b ab.1 ab.2 A (t-T))))
    simpa only [plan,ZeroPublicCausal.plan,appendPlan,if_neg h,T] using m

def ask (a s : ℝ) (hs : 0<s) (p : ZeroPublicRisk.Seeds s hs) : Rule (Fin n × Fin n) ℚ :=
  queryRule (fun _ => True) (CachedCompiler.cached (plan a s hs p))

def decode (a s : ℝ) (hs : 0<s) (p : ZeroPublicRisk.Seeds s hs) :
    Transcript (Fin n × Fin n) ℚ → IntervalSolver.State (Fin n) (Fin n) :=
  readOutput (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n)) (fun _ => True)
    (CachedCompiler.cached (plan a s hs p)) (answer a s hs p) (horizon n a s hs)

/-- Cost and output are projections of the same public query transcript. -/
theorem realized (hn : 1<n) (a s : ℝ) (hs : 0<s) (p : ZeroPublicRisk.Seeds s hs) (A : MatrixBoard n) :
    let tr := run (ask a s hs p) (fun _ => A) (horizon n a s hs)
    decode a s hs p tr = answer a s hs p A ∧
      queryCount tr = (CachedCompiler.seen (plan a s hs p) A (horizon n a s hs)).card ∧
      queryCount tr ≤ ∑ j ∈ range (horizon n a s hs), (plan a s hs p A j).length := by
  let h := CachedCompiler.cached_causal (causal hn a s hs p)
  exact ⟨compiled_output h A trivial _,(compiled_cost h A trivial).trans (CachedCompiler.cached_count ..),
    (compiled_cost h A trivial).le.trans (sum_le_sum fun j _ => CachedCompiler.cached_batch_le _ A j)⟩

theorem solver (hn : 1<n) (a s : ℝ) (ha : 0<a) (ha1 : a<1) (hs : 0<s) (hs1 : s<1) :
    ∃ T : ℕ, (T:ℝ) ≤ ZeroPublicScale.batchFactor a / Real.sqrt s ∧
      ∃ (q : ZeroPublicRisk.Seeds s hs → Rule (Fin n × Fin n) ℚ)
        (read : ZeroPublicRisk.Seeds s hs → Transcript (Fin n × Fin n) ℚ → IntervalSolver.State (Fin n) (Fin n)),
        Guarantee n a s hs T q read := by
  refine ⟨horizon n a s hs,ZeroPublicSchedule.public_batches hn a ha hs hs1,ask a s hs,decode a s hs,?_⟩
  intro A hA tr count
  let M := realBoard A
  let k := verifierCount n s
  let E := backup M a s hs
  let μ := law s hs
  let e := s/2
  let he : 0<e := half_pos hs
  let ξ := adjusted n a s
  let Q := ∑ j ∈ range (stages e he), DenseSchedule.queryStage n (H a) a (κ a) ξ j
  have cm : Measurable count := by
    have eq : count = fun p => (CachedCompiler.seen (plan a s hs p) A (horizon n a s hs)).card :=
      funext fun p => (realized hn a s hs p A).2.1
    rw [eq]
    exact ZeroPublicMeas.seen_measurable (plan a s hs) A _ (fun j _ => coordinate a s hs A j)
  have cap (p) : count p ≤ n^2 := by
    rw [show count p = _ from (realized hn a s hs p A).2.1]
    simpa only [Fintype.card_prod,Fintype.card_fin,←sq] using
      (card_le_univ (CachedCompiler.seen (plan a s hs p) A (horizon n a s hs)))
  refine ⟨fun p => ?_,cm,cap,le_min ?_ ?_⟩
  · rw [(realized hn a s hs p A).1]
    exact ZeroPublicCausal.answer_correct _ s hs.le (samplePositive (n:=n) s hs) _ A
  · calc
      _ ≤ ∫ _ : ZeroPublicRisk.Seeds s hs, (n:ℝ)^2 ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => Nat.cast_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun p => by
            change (count p:ℝ) ≤ (n:ℝ)^2
            exact_mod_cast cap p)
      _ = _ := by simp
  · have hx := adjusted_range (NeZero.pos n) a hs hs1
    have point (p : ZeroPublicRisk.Seeds s hs) : (count p:ℝ) ≤ ((Q:ℝ)+2*(n:ℝ)*k) + (if p ∈ E then (n:ℝ)^2 else 0) := by
      have head := (realized hn a s hs p A).2.2
      change count p ≤ ∑ j ∈ range (length n a e he+2), (ZeroPublicCausal.plan
         (EarlyPublic.plan a e ξ he p.1) (length n a e he) (fun B => candidate (realBoard B) a s hs p.1)
         s (samplePositive (n:=n) s hs) (fun b => ZeroPublicSampler.sample k b p.2) A j).length at head
      rw [ZeroPublicCausal.plan_cost] at head
      have hstep : _ ≤ Q := EarlyPublic.plan_cost hn a e ξ he hx.1 hx.2 p.1 A
      have hsamp := ZeroPublicSampler.cost_bound M s (samplePositive (n:=n) s hs)
        (candidate M a s hs p.1) p.2
      have hcast := Nat.cast_le (α:=ℝ) |>.mpr (head.trans (Nat.add_le_add_right hstep _))
      push_cast only [Nat.cast_add] at hcast
      apply hcast.trans
      change (Q:ℝ) + ZeroPublicSampler.cost M s _ _ _ ≤ _
      change (Q:ℝ) + ZeroPublicSampler.cost M s _ _ _ ≤ (Q + 2*n*k) + (if ZeroPublicSampler.bad M s _ _ p.2 then (n:ℝ)^2 else 0)
      linarith only [hsamp]
    have cRM : Measurable (fun p => (count p:ℝ)) :=
      (measurable_of_countable (fun x : ℕ => (x:ℝ))).comp cm
    have raw := ZeroPublicProduct.cost_bound μ E (measurable_backup M a s hs) (fun p => (count p:ℝ))
      ((Q:ℝ)+2*(n:ℝ)*k) ((n:ℝ)^2) cRM (fun _ => Nat.cast_nonneg _) point
    have mass := fallback_mass hn M hA a s ha hs hs1
    have surcharge : μ.real E * (n:ℝ)^2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right mass (sq_nonneg _)).trans (ZeroError.backup_surcharge (NeZero.pos n))
    have total : (Q:ℝ)+2*(n:ℝ)*k+1 ≤ ZeroPublicScale.queryFactor a * GroupedUniformRates.scale n a s :=
      ZeroPublicSchedule.public_entries hn ha ha1 hs hs1
    linarith only [raw,surcharge,total]

#print axioms solver
end
end Paper01.Upper.ZeroPublicSolver
