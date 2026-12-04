import NearUnion
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! Geometric collision probabilities on the product of the independent
label and noise spaces. First hold the entire noise table fixed and count
the visible batches on label fibers. Then sum over noise tables. -/
namespace Paper01.PairRiskCount

open Finset
open scoped Classical
noncomputable section

variable {Ω Γ T K X : Type*} [Fintype Ω] [Fintype Γ] [Fintype T]

def Hit (batch : Γ → T → Ω → List X) (pred : T → Ω → X → Prop) (w : Ω) (z : Γ) : Prop :=
  ∃ t, ∃ x ∈ batch z t w, pred t w x

/-- Finite Fubini in the order needed for conditioning on the noise table. -/
theorem product_filter (P : Ω → Γ → Prop) :
    ((univ.filter (fun v : Ω × Γ => P v.1 v.2)).card : ℝ) =
      ∑ z : Γ, ((univ.filter (fun w : Ω => P w z)).card : ℝ) := by
  classical
  have h : (univ.filter (fun v : Ω × Γ => P v.1 v.2)).card =
      ∑ z : Γ, (univ.filter (fun w => P w z)).card := by
    simp only [card_filter, Fintype.sum_prod_type]
    rw [sum_comm]
  rw [h, Nat.cast_sum]

theorem ordinary (key : T → Ω → K) (batch : Γ → T → Ω → List X)
    (pred : T → Ω → X → Prop) (p : ℝ) (B : ℕ) (hp : 0 ≤ p)
    (visible : ∀ z t u w, key t u = key t w → batch z t u = batch z t w)
    (cell : ∀ z t u x, x ∈ batch z t u →
      ((univ.filter (fun w => key t w = key t u ∧ pred t w x)).card : ℝ) ≤
        (univ.filter (fun w => key t w = key t u)).card * p)
    (budget : ∀ z w, ∑ t, (batch z t w).length ≤ B) :
    ((univ.filter (fun v : Ω × Γ => Hit batch pred v.1 v.2)).card : ℝ) ≤
      Fintype.card (Ω × Γ) * (B : ℝ) * p := by
  rw [product_filter (Hit batch pred)]
  calc
    (∑ z : Γ, ((univ.filter (fun w => Hit batch pred w z)).card : ℝ)) ≤
        ∑ _z : Γ, (Fintype.card Ω : ℝ) * (B : ℝ) * p := by
      apply sum_le_sum
      intro z _
      convert! NearUnion.adaptive_union key (batch z) pred p B hp (visible z)
        (cell z) (budget z) using 1; congr!
    _ = (Fintype.card (Ω × Γ) : ℝ) * B * p := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
      ring

/-- Union bound on a fixed information fiber, with a common denominator. -/
theorem fiber_or (key : Ω → K) (u : Ω) (P Q : Ω → Prop) (a b : ℝ)
    (hP : ((univ.filter fun w => key w = key u ∧ P w).card : ℝ)
      ≤ (univ.filter fun w => key w = key u).card * a)
    (hQ : ((univ.filter fun w => key w = key u ∧ Q w).card : ℝ)
      ≤ (univ.filter fun w => key w = key u).card * b) :
    ((univ.filter fun w => key w = key u ∧ (P w ∨ Q w)).card : ℝ)
      ≤ (univ.filter fun w => key w = key u).card * (a+b) := by
  let A := univ.filter fun w => key w = key u ∧ P w
  let B := univ.filter fun w => key w = key u ∧ Q w
  have eq : (univ.filter fun w => key w = key u ∧ (P w ∨ Q w)) = A ∪ B := by
    ext w
    simp [A,B,and_or_left]
  rw [eq, mul_add]
  exact (show (((A ∪ B).card : ℕ) : ℝ) ≤ A.card + B.card by
    exact_mod_cast card_union_le A B).trans (add_le_add hP hQ)

/-- Combine the ordinary geometric events with the separately charged
terminal/noise event on the same physical product space. -/
theorem merge (ordinaryBad noiseBad : Finset (Ω × Γ)) (B : ℕ) (pL pN : ℝ)
    (hL : (ordinaryBad.card : ℝ) ≤ Fintype.card (Ω × Γ) * (B : ℝ) * pL)
    (hN : (noiseBad.card : ℝ) ≤ Fintype.card (Ω × Γ) * (B : ℝ) * pN) :
    ((ordinaryBad ∪ noiseBad).card : ℝ) ≤ Fintype.card (Ω × Γ) * (B : ℝ) * (pL+pN) := by
  rw [mul_add]
  exact (show (((ordinaryBad ∪ noiseBad).card:ℕ):ℝ) ≤ ordinaryBad.card + noiseBad.card by
    exact_mod_cast card_union_le ordinaryBad noiseBad).trans (add_le_add hL hN)

#print axioms ordinary
#print axioms fiber_or
#print axioms merge
end
end Paper01.PairRiskCount
