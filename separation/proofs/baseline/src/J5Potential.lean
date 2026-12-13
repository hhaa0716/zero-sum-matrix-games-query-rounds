import J5Node

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b σ : ℝ} {i : Fin n} {v : Row n} {c : Cell n}

namespace Node
variable {D D' : Node n} {j : Fin n}

theorem comp (h : 0 < D.term θ x j) :
    D.term θ x j * coef θ (D.w θ x j) =
      θ * D.y x j + (1-θ) * D.z θ x j * F θ := by
  have e : D.term θ x j * D.w θ x j = θ * D.y x j :=
    mul_div_cancel₀ _ h.ne'
  have f : D.term θ x j * (1-D.w θ x j) = (1-θ)*D.z θ x j := by
    rw [mul_sub,mul_one,e]; unfold term;ring
  rw [coef,mul_add,← mul_assoc _ _ (F θ),e,f]

theorem Jump.termEq (J : Jump D D' θ x j b) (h : 0 < D.term θ x j) :
    D'.term θ x j = D.term θ x j * (1+coef θ (D.w θ x j)*b) := by
  rw [mul_add,← mul_assoc _ _ b,comp h,mul_one]
  unfold term
  rw [J.yy,J.zz];ring

theorem Jump.wEq (J : Jump D D' θ x j b) (h : 0 < D.term θ x j) :
    D'.w θ x j = nextW θ (D.w θ x j) b := by
  unfold nextW
  rw [w,J.yy,J.termEq h]
  simp only [w,div_eq_mul_inv,mul_inv_rev]
  ring

theorem Jump.massEq (J : Jump D D' θ x j b) (h : 0 < D.term θ x j) :
    D'.mass θ x = D.mass θ x * prob θ (D.w θ x j) b := by
  have e : ∏ k ∈ univ.erase j, D'.term θ x k = ∏ k ∈ univ.erase j, D.term θ x k := by
    apply prod_congr rfl
    intro k hk
    obtain ⟨Y,Z⟩ := J.rest k (mem_erase.mp hk).1
    simp [term,Y,Z]
  unfold mass prob
  rw [J.dd,← prod_erase_mul _ (D'.term θ x) (mem_univ j),
    ← prod_erase_mul _ (D.term θ x) (mem_univ j),e,J.termEq h]
  ring

theorem Jump.totalEq (J : Jump D D' θ x j b) (h : 0 < D.term θ x j) :
    total θ (D'.w θ x) = total θ (D.w θ x) +
       (pot θ (nextW θ (D.w θ x j) b)-pot θ (D.w θ x j)) := by
  have e : ∑ k ∈ univ.erase j, pot θ (D'.w θ x k) =
      ∑ k ∈ univ.erase j, pot θ (D.w θ x k) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨Y,Z⟩ := J.rest k (mem_erase.mp hk).1
    simp [w,term,Y,Z]
  unfold total
  rw [← sum_erase_add _ (fun k => pot θ (D'.w θ x k)) (mem_univ j),
    ← sum_erase_add _ (fun k => pot θ (D.w θ x k)) (mem_univ j),e,J.wEq h]
  ring

def cost (D : Node n) (θ r x : ℝ) (q : ℕ) :=
  64*r^4*n*θ^2 + (64*r^2)*total θ (D.w θ x) + q*(64*r^2)*(16*r^2*θ)
def cap (D : Node n) (θ r x : ℝ) (q : ℕ) :=
  D.mass θ x * exp (D.cost θ r x q)

theorem Jump.capEq (J : Jump D D' θ x j b) (h : 0 < D.term θ x j) (r : ℝ) (q : ℕ) :
    D'.cap θ r x q = D.cap θ r x q * (prob θ (D.w θ x j) b *
      exp ((64*r^2)*(pot θ (nextW θ (D.w θ x j) b)-pot θ (D.w θ x j)))) := by
  unfold cap
  have e : D'.cost θ r x q = D.cost θ r x q +
      (64*r^2)*(pot θ (nextW θ (D.w θ x j) b)-pot θ (D.w θ x j)) := by
    unfold cost;rw [J.totalEq h];ring
  rw [J.massEq h,e,exp_add];ring

theorem updated (hv : ∀ j, |v j| ≤ r) (hx : |x| ≤ r) (i k : Fin n) :
    |Function.update v i x k| ≤ r := by
  by_cases e : k=i
  · simpa [e] using hx
  · simpa [e] using hv k

theorem Ready.capStep (R : D.Ready i S) (H : Scale θ r) (hx : |x| ≤ r)
    (hc : c ∉ S) (hv : ∀ j, |v j| ≤ r) (q : ℕ) :
    (D.push θ i v c 1).cap θ r x q + (D.push θ i v c (-1)).cap θ r x q ≤
      D.cap θ r x (q+1) := by
  obtain ⟨h,hv'⟩ := R.pos H hx c.2
  have h1 : 64*r^2 ≤ 1 := by nlinarith [H.radius,H.short]
  have bound := step (by positivity) h1 H.pos H.small hv' (updated hv hx i c.1) H.short
  have non : 0 ≤ D.cap θ r x q := mul_nonneg (R.mass H hx) (exp_pos _).le
  have e : D.cost θ r x (q+1) = D.cost θ r x q + 64*r^2*(16*r^2*θ) := by
    unfold cost;push_cast;ring
  rw [(R.jump hc θ x v 1).capEq h, (R.jump hc θ x v (-1)).capEq h,
    one_mul,neg_one_mul,← mul_add]
  exact (mul_le_mul_of_nonneg_left bound non).trans_eq (by unfold cap;rw [e,exp_add,mul_assoc])

#print axioms Ready.capStep
end Node
end
end Matched.Center