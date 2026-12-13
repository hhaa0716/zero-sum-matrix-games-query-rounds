import Z3Facts
import S3History

/-! Local hypothesis for one block. It need only realize the transition
on a single visible start fibre. The action table on that fibre may depend
on its input weights, including when those weights do not sum to one. -/
namespace Thin
open Finset Batch2 BinaryReduction.FrontTwoBatch
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ}

def Block (P : Param n M s) (B : ℕ) : Prop :=
  ∀ (J : ℕ), 0 < J → ∀ (t m : ℕ), t+m ≤ M → m ≤ B →
    ∀ (x : Grid n J → Match P) (v : ShowGame n) (w : Grid n J → ℝ),
    (∀ a, Reach P (board a) t (x a)) → (∀ a, 0 ≤ w a) →
    (∀ a, w a ≠ 0 → see P (x a) = v) →
    ∃ (q : Requests n J) (y : Grid n J → Match P),
      (∀ a, see P (x a) = v → Reach P (board a) (t+m) (y a)) ∧
      (∀ i < 3, ∀ a b, see P (x a) = v → see P (x b) = v →
        agree q a b i → q a i = q b i) ∧
      (∀ a b, see P (x a) = v → see P (x b) = v →
        agree q a b 3 → see P (y a) = see P (y b)) ∧
      (∀ a, see P (x a) = v → credit P (board a) (t+m) (y a) < 1 →
        credit P (board a) t (x a) < 1 ∧
        (paid q a 3:ℝ) ≤ (y a).cost - ((x a).cost:ℝ) + 3*((m:ℝ)/M)*charge P) ∧
      ∑ a, w a * (min 1 (credit P (board a) (t+m) (y a)) -
        min 1 (credit P (board a) t (x a))) ≤ (∑ a, w a)*((m:ℝ)/(32*M))

def FullTree (P : Param n M s) (R : ℕ) : Prop :=
  ∀ J : ℕ, 0 < J → ∀ p : Grid n J → ℝ, Prob p →
    ∃ q : Requests n J, causal q (3*R) ∧
    ∃ y : Grid n J → Match P,
      (∀ a b, agree q a b (3*R) → see P (y a) = see P (y b)) ∧
      (∀ a, Reach P (board a) M (y a)) ∧
      (∀ a, credit P (board a) M (y a) < 1 → (paid q a (3*R):ℝ) ≤ 4*charge P) ∧
      E p (fun a => min 1 (credit P (board a) M (y a))) ≤ 1/8

#print axioms Block
#print axioms FullTree
end
end Thin
