import Edge2Coins

/-! Elementary finite pushforwards. No regularity assumption on support or
injectivity of the padding is used. -/
namespace Edge2.Advice
open Finset
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A]
def send (f : I → A) (x : I → ℝ) (a : A) := ∑ i, x i * flag (f i = a)
theorem sendE (f : I → A) (x : I → ℝ) (g : A → ℝ) :
    E (send f x) g = E x (fun i => g (f i)) := by
  classical
  unfold E send
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (f i)]
  · rw [flag_yes rfl,mul_one]
  · intro a _ ne
    rw [flag_no (Ne.symm ne),mul_zero,zero_mul]
  · simp
theorem sendDist (f : I → A) {x : I → ℝ} (h : Dist x) : Dist (send f x) := by
  refine ⟨fun _ => sum_nonneg (fun i _ => mul_nonneg (h.1 i) (flag_nn _)),?_⟩
  simpa [E] using (sendE f x (fun _ => 1)).trans (h.const 1)

def avg (K : ℕ) (_ : Fin K) : ℝ := 1/K
theorem avgDist {K : ℕ} (hK : 0 < K) : Dist (avg K) := by
  have e : 0 < (K:ℝ) := by positivity
  refine ⟨fun _ => by unfold avg;positivity,?_⟩
  rw [show avg K = fun _ => (1:ℝ)/K by rfl,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
theorem E_both (x : I → ℝ) (y : A → ℝ) (g : I × A → ℝ) :
    E (fun p : I × A => x p.1 * y p.2) g =
      E x (fun i => E y (fun a => g (i,a))) := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [mul_sum,mul_assoc]
theorem bothDist {x : I → ℝ} {y : A → ℝ} (hx : Dist x) (hy : Dist y) :
    Dist (fun p : I × A => x p.1 * y p.2) := by
  refine ⟨fun p => mul_nonneg (hx.1 p.1) (hy.1 p.2),?_⟩
  have e := E_both x y (fun _ => 1)
  rw [show (fun _ : I => E y (fun _ => (1:ℝ))) = fun _ => 1 by
    funext;exact hy.const _,hx.const] at e
  simpa [E] using e

theorem uniqueFlag (a : A) : ∑ b, flag (b = a) = 1 := by
  classical
  rw [sum_eq_single a]
  · exact flag_yes rfl
  · exact fun b _ hb => flag_no hb
  · simp
theorem uniqueFlag' (a : A) : ∑ b, flag (a = b) = 1 := by
  classical
  rw [sum_eq_single a]
  · exact flag_yes rfl
  · exact fun b _ hb => flag_no (Ne.symm hb)
  · simp
#print axioms sendE
#print axioms sendDist
#print axioms bothDist
end
end Edge2.Advice