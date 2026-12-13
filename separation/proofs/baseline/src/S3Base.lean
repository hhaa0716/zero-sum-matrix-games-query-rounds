import B6Caps
import Batch2Exists

/-! Interface between the potential construction and the raw-model compiler.
Only the visible projection can be used by the action selector. -/
namespace Thin
open Batch2 BinaryReduction.FrontTwoBatch Paper01.Upper.IntervalSolver
noncomputable section

structure Protocol (n : ℕ) [NeZero n] (S V D : Type) (M : ℕ) (Q ε : ℝ) where
  visible : S → V
  ask : V → D → Finset (Cell n)
  update : Board n → S → D → S
  out : V → Answer n
  cost : V → ℕ
  ok : Board n → ℕ → S → Prop
  pot : Board n → ℕ → S → ℝ
  causal : ∀ (A B : Board n) (x y : S) (d : D), visible x = visible y →
    (∀ c ∈ ask (visible x) d, A c = B c) →
    visible (update A x d) = visible (update B y d)
  initial : ∀ (J : ℕ), 0 < J → ∀ p : Grid n J → ℝ, Prob p →
    ∃ x : S, cost (visible x) = 0 ∧ (∀ a : Grid n J, ok (board a) 0 x) ∧
      E p (fun a => pot (board a) 0 x) ≤ 1/8
  preserve : ∀ (J : ℕ), 0 < J → ∀ (a : Grid n J) (t : ℕ), t < M →
    ∀ (x : S) (d : D), ok (board a) t x →
    ok (board a) (t+1) (update (board a) x d) ∧
      cost (visible (update (board a) x d)) = cost (visible x) + (ask (visible x) d).card
  progress : ∀ (J : ℕ), 0 < J → ∀ (t : ℕ), t < M →
    ∀ (w : Grid n J → ℝ) (x : Grid n J → S) (v : V), (∀ a, 0 ≤ w a) →
    (∀ a, ok (board a) t (x a)) → (∀ a, w a ≠ 0 → visible (x a) = v) →
    ∃ d : D, ∑ a, w a * (pot (board a) (t+1) (update (board a) (x a) d) -
      pot (board a) t (x a)) ≤ 0
  final : ∀ (J : ℕ), 0 < J → ∀ (a : Grid n J) (x : S), ok (board a) M x →
    0 ≤ pot (board a) M x ∧ (pot (board a) M x < 1 →
      (cost (visible x) : ℝ) ≤ Q ∧ sound (realGame (board a)) (out (visible x)) ∧
        width (out (visible x)) ≤ ε)

#print axioms Protocol
end
end Thin
