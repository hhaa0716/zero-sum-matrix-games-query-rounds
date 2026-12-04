import CausalComposition
import VaryingSeed

/-! Compose actors using a fixed product tape. At each stage its seed is
fixed across alternative input tables. The next bracket can depend on every
earlier answer. The actual terminal result is the recursive private-tape
run used in the sampling law. -/
namespace Paper01.Upper.SeededStages

open Finset
variable {Cell Entry X Z : Type} {S : ℕ → Type}

def span (L : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i => L i + span L k (i+1)

theorem span_eq (L : ℕ → ℕ) (k i : ℕ) :
    span L k i = ∑ t ∈ range k, L (i+t) := by
  induction k generalizing i with
  | zero => simp [span]
  | succ k ih =>
    rw [span, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm (L i)]
    apply congrArg (· + L i)
    apply sum_congr rfl
    intro t _
    congr 1
    omega

def plan (P : ℕ → X → Z → CausalCompiler.Plans Cell Entry) (L : ℕ → ℕ)
    (sample : CausalCompiler.Board Cell Entry → (i : ℕ) → X → Z → S i)
    (advance : CausalCompiler.Board Cell Entry → (i : ℕ) → X → S i → X) :
    (k : ℕ) → ℕ → X → (Fin k → Z) → CausalCompiler.Plans Cell Entry
  | 0, _, _, _ => fun _ _ => []
  | k+1, i, x, u => CausalCompiler.appendPlan (P i x (u 0)) (L i)
      (fun A => advance A i x (sample A i x (u 0)))
      (fun x' => plan P L sample advance k (i+1) x' (fun t => u t.succ))

theorem causal (ok : CausalCompiler.Board Cell Entry → Prop)
    (P : ℕ → X → Z → CausalCompiler.Plans Cell Entry) (L : ℕ → ℕ)
    (sample : CausalCompiler.Board Cell Entry → (i : ℕ) → X → Z → S i)
    (advance : CausalCompiler.Board Cell Entry → (i : ℕ) → X → S i → X)
    (hc : ∀ i x z, CausalCompiler.Causal ok (P i x z)
      (fun A => advance A i x (sample A i x z)) (L i))
    (k i : ℕ) (x : X) (u : Fin k → Z) :
    CausalCompiler.Causal ok (plan P L sample advance k i x u)
      (fun A => VaryingSeed.run (sample A) (advance A) k i x u) (span L k i) := by
  induction k generalizing i x with
  | zero =>
    constructor
    · intro A B _ _ t h
      change t < 0 at h
      omega
    · intro A B _ _ _
      rfl
  | succ k ih =>
    exact CausalCompiler.append_causal (hc i x (u 0))
      (fun x' => ih (i+1) x' (fun j => u j.succ))

theorem raw_bound (ok : CausalCompiler.Board Cell Entry → Prop)
    (P : ℕ → X → Z → CausalCompiler.Plans Cell Entry) (L Q : ℕ → ℕ)
    (sample : CausalCompiler.Board Cell Entry → (i : ℕ) → X → Z → S i)
    (advance : CausalCompiler.Board Cell Entry → (i : ℕ) → X → S i → X)
    (cost : ∀ i x z A, ok A → (∑ t ∈ range (L i), (P i x z A t).length) ≤ Q i)
    (k i : ℕ) (x : X) (u : Fin k → Z) (A : CausalCompiler.Board Cell Entry) (ha : ok A) :
    (∑ t ∈ range (span L k i), (plan P L sample advance k i x u A t).length) ≤ span Q k i := by
  induction k generalizing i x with
  | zero => simp [span]
  | succ k ih =>
    rw [span, plan, CausalCompiler.append_cost, span]
    exact Nat.add_le_add (cost i x (u 0) A ha) (ih (i+1) _ (fun j => u j.succ))
#print axioms causal
#print axioms raw_bound
end Paper01.Upper.SeededStages
