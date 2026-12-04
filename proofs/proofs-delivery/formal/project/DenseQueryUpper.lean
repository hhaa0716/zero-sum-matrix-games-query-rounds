import DenseSeedCausal
import DenseMainSeed
import RandomizedCompiler

/-! §4 in the explicit query model. The private-tape distribution,
history-only queries and decoder precede the unknown matrix. Both
guarantees hold for the same output; the cost cap holds on every tape. -/
namespace Paper01.Upper.DenseQueryUpper
open Paper01.Adaptive CausalCompiler DenseMainSeed DenseBasicSchedule
open MeasureTheory
open scoped Classical
noncomputable section

def input {n : ℕ} (A : Board (Fin n × Fin n) ℚ) : DenseStage.Matrix n :=
  fun i j => (A (i,j):ℝ)

def correct {n : ℕ} [NeZero n] (A : Board (Fin n × Fin n) ℚ) (s : ℝ) (z : DenseOuter.State n) :=
  ¬ DenseOuter.unsuccessful (input A) s z

theorem realized {n : ℕ} [NeZero n] (s : ℝ) (hs : 0<s) :
    ∃ (ask : Seeds s hs → Rule (Fin n × Fin n) ℚ)
      (out : Seeds s hs → Transcript (Fin n × Fin n) ℚ → DenseOuter.State n),
      ∀ (A : Board (Fin n × Fin n) ℚ), (∀ i j, input A i j ∈ Set.Icc (0:ℝ) 1) →
        let tr := fun w => run (ask w) (fun _ => A) (batches s hs)
        (∀ w, out w (tr w) = outcome (input A) s hs w) ∧
        (∀ w, queryCount (tr w) ≤ queries s hs n (DenseExplicit.allowance s hs)) ∧
        MeasurableSet {w | correct A s (out w (tr w))} ∧
        5/6 ≤ (law s hs).real {w | correct A s (out w (tr w))} := by
  let P : Seeds s hs → Board (Fin n × Fin n) ℚ → ℕ → List (Fin n × Fin n) :=
    fun w => DenseSeedCausal.plan s hs w
  let answer := fun (w : Seeds s hs) (A : Board (Fin n × Fin n) ℚ) => outcome (input A) s hs w
  let ok := fun A : Board (Fin n × Fin n) ℚ => ∀ i j, input A i j ∈ Set.Icc (0:ℝ) 1
  have causal (w : Seeds s hs) : Causal ok (P w) (answer w) (batches s hs) := by
    have all := DenseSeedCausal.causal (n := n) s hs w
    exact ⟨fun A B _ _ t ht agree => all.next A B trivial trivial t ht agree,
      fun A B _ _ agree => all.final A B trivial trivial agree⟩
  obtain ⟨ask,out,h⟩ := RandomizedCompiler.compile (law s hs) ok P answer (batches s hs)
    (none : DenseOuter.State n) (fun A z => correct A s z) (5/6)
    (queries s hs n (DenseExplicit.allowance s hs)) causal
    (fun A _ w => DenseSeedCausal.raw_bound s hs w A)
    (fun A hA => success_probability (input A) hA s hs)
  exact ⟨ask,out,h⟩

theorem public_solver {n : ℕ} [NeZero n] (s : ℝ) (hs : 0<s) :
    ∃ (ask : Seeds s hs → Rule (Fin n × Fin n) ℚ)
      (out : Seeds s hs → Transcript (Fin n × Fin n) ℚ → DenseOuter.State n),
      ∀ (A : Board (Fin n × Fin n) ℚ), (∀ i j, input A i j ∈ Set.Icc (0:ℝ) 1) →
        let tr := fun w => run (ask w) (fun _ => A) (batches s hs)
        (∀ w, queryCount (tr w) ≤ queries s hs n (DenseExplicit.allowance s hs)) ∧
        MeasurableSet {w | correct A s (out w (tr w))} ∧
        5/6 ≤ (law s hs).real {w | correct A s (out w (tr w))} := by
  obtain ⟨ask,out,ok⟩ := realized (n := n) s hs
  exact ⟨ask,out,fun A hA => (ok A hA).2⟩

#print axioms public_solver
end
end Paper01.Upper.DenseQueryUpper
