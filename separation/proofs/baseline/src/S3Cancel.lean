import Z3Play

/-! Product weights cancel every pure unilateral gain. The outer input
weights may even be signed; a positive reference cell supplies strictness. -/
namespace Thin
open Finset Batch2 BinaryReduction.FrontTwoBatch
noncomputable section

theorem paired_zero {X : Type} [Fintype X] (u f : X → ℝ) :
    ∑ i, u i * (∑ j, (f j-f i)*u j) = 0 := by
  let b := fun i j => u i * ((f j-f i)*u j)
  have e : (∑ i, ∑ j, b i j) = -(∑ i, ∑ j, b i j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by unfold b; ring
  simp only [mul_sum]
  unfold b at e
  linarith

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem cell_zero (u : Label n → ℝ) (A : Board n) :
    ∑ c : Cell n, u (true,c.1) * u (false,c.2) *
      (∑ i, gain A c i * u i) = 0 := by
  let x := fun i => u (true,i)
  let y := fun j => u (false,j)
  let b := fun i j => play A (i,j)
  let R := fun i j => ∑ k, (b k j - b i j)*x k
  let C := fun i j => ∑ k, (-b i k - -b i j)*y k
  have split (i j : Fin n) : (∑ l, gain A (i,j) l * u l) = R i j + C i j := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    apply congrArg₂ (· + ·)
    · simp [gain,hit,R,b,x]
    · unfold C
      exact sum_congr rfl (fun k _ => by change (b i j-b i k)*y k = _;ring)
  rw [Fintype.sum_prod_type]
  simp only [split,mul_add,sum_add_distrib]
  have r : ∑ i, ∑ j, x i * y j * R i j = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      _ = y j * ∑ i, x i * R i j := by
        rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ i,x i * R i j) = 0 from paired_zero x (fun i => b i j),mul_zero]
  have c : ∑ i, ∑ j, x i * y j * C i j = 0 := by
    apply sum_eq_zero
    intro i _
    calc
      _ = x i * ∑ j, y j * C i j := by
        rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ j,y j * C i j) = 0 from paired_zero y (fun j => -b i j),mul_zero]
  exact (congrArg₂ (· + ·) r c).trans (add_zero _)

theorem cancel (u : Label n → ℝ) (hu : ∀ i, 0 ≤ u i) (h0 : ∀ b, 0 < u (b,0))
    {I : Type} [Fintype I] (A : I → Board n) (w : I → ℝ) :
    ∃ c : Cell n, ∑ a, w a * (∑ i, gain (A a) c i * u i) ≤ 0 := by
  let h := fun c : Cell n => u (true,c.1) * u (false,c.2)
  let g := fun a c => ∑ i, gain (A a) c i * u i
  have e : ∑ c, h c * (∑ a, w a * g a c) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    calc
      _ = w a * ∑ c, h c * g a c := by
        rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ c,h c * g a c)=0 from cell_zero u (A a),mul_zero]
  by_contra! positive
  have pos : 0 < ∑ c, h c * (∑ a,w a * g a c) :=
    sum_pos' (fun c _ => mul_nonneg (mul_nonneg (hu _) (hu _)) (positive c).le)
      ⟨(0,0),mem_univ _,mul_pos (mul_pos (h0 true) (h0 false)) (positive _)⟩
  exact pos.ne' e

#print axioms paired_zero
#print axioms cell_zero
#print axioms cancel
end
end Thin
