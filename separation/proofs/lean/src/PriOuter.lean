import V2Nodes
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Pri
open Polynomial Polynomial.Chebyshev Finset Real Matched
noncomputable section

private theorem ext_span {v C : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 < C) :
    span (cosh v)*(C^2/8) ≤ (10*C/v)^2 := by
  have hx : 1 < cosh v := (one_lt_cosh (x:=v)).mpr hv.ne'
  have ep := exp_pos v
  have e1 := add_one_le_exp v
  have e2 := (exp_le_exp.mpr hv1).trans (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
  have c : 2*(cosh v-1)*exp v = (exp v-1)^2 := by
    rw [cosh_eq,exp_neg]
    field_simp
    ring
  have b : v^2 ≤ 6*(cosh v-1) := by
    nlinarith [mul_le_mul_of_nonneg_left e2 (sub_nonneg.mpr hx.le)]
  have p : 0 < cosh v - 1 := by linarith
  have a : v^2*(cosh v+1) ≤ 100*(cosh v-1) := by
    nlinarith [mul_le_mul_of_nonneg_right (show v^2 ≤ 1 by nlinarith) p.le]
  unfold span stretch
  field_simp
  nlinarith

private theorem ext_eval {ι : Type} [Fintype ι] (b w : ι → ℝ) {L : ℕ}
    (mom : ∀ k : ℕ, k ≤ L → ∑ i, w i * b i ^ k = (0:ℝ)^k)
    (P : ℝ[X]) (hp : P.natDegree ≤ L) : ∑ i, w i * P.eval (b i) = P.eval 0 := by
  simp only [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← mom k ((mem_range_succ_iff.mp hk).trans hp),mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Signed interpolation on two exterior intervals. The Chebyshev nodes live
in the squared coordinate, and the two square roots receive equal weights. -/
theorem outer (L : ℕ) {v C : ℝ} (hv : 0<v) (hv1 : v ≤ 1) (hC : 0<C) :
    ∃ (ι : Type) (_inst : Fintype ι) (b w : ι → ℝ),
      (∀ i, C ≤ |b i| ∧ |b i| ≤ 10*C/v) ∧ (∑ i, |w i|) ≤ Real.exp (L*v) ∧
      ∀ (P : Polynomial ℝ), P.natDegree ≤ L → ∑ i, w i * P.eval (b i) = P.eval 0 := by
  let x := cosh v
  let f : Fin (L+1) → ℝ := fun i => bias x (-(C^2/8)) (node L i.val)
  let d : Fin (L+1) → ℝ := fun i => Real.sqrt (f i)
  let p : Fin (L+1) → ℝ := fun i => weight L x i.val
  have hx : 1 < x := (one_lt_cosh (x:=v)).mpr hv.ne'
  have hf (i : Fin (L+1)) : C^2 ≤ f i ∧ f i ≤ (10*C/v)^2 := by
    have hb := bias_mem hx (show 0 < C^2/8 by positivity) (node_mem_Icc (n:=L) (i:=i.val))
    have eq : f i = -bias x (C^2/8) (node L i.val) := by unfold f bias; ring
    have h := ext_span hv hv1 hC
    rw [eq]
    constructor <;> linarith
  have hd (i : Fin (L+1)) : (d i)^2 = f i :=
    sq_sqrt ((sq_nonneg _).trans (hf i).1)
  have bound (i : Fin (L+1)) : C ≤ |d i| ∧ |d i| ≤ 10*C/v := by
    have a : 0 < 10*C/v := by positivity
    have ab := abs_nonneg (d i)
    constructor <;> nlinarith [sq_abs (d i),hd i,(hf i).1,(hf i).2]
  let b : Fin (L+1) ⊕ Fin (L+1) → ℝ := Sum.elim d (fun i => -d i)
  let w : Fin (L+1) ⊕ Fin (L+1) → ℝ :=
    Sum.elim (fun i => p i / 2) (fun i => p i / 2)
  refine ⟨_,inferInstance,b,w,?_,?_,ext_eval b w ?_⟩
  · rintro (i|i) <;> simpa [b] using bound i
  · have h : (∑ i, |p i|) ≤ exp (L*v) :=
      (Fin.sum_univ_eq_sum_range (fun i => |weight L x i|) (L+1)).le.trans (variation L hv)
    rw [Fintype.sum_sum_type, ← sum_add_distrib]
    apply le_trans _ h
    apply sum_le_sum
    intro i _
    change |p i / 2| + |p i / 2| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  · intro k hk
    rw [Fintype.sum_sum_type, ← sum_add_distrib]
    change (∑ i, ((p i/2) * d i ^ k + (p i/2) * (-d i)^k)) = _
    obtain ⟨j,hj|hj⟩ := k.even_or_odd'
    · have e : ∑ i, p i * f i ^ j = (0:ℝ)^j :=
        (Fin.sum_univ_eq_sum_range (fun i => weight L x i *
          (bias x (-(C^2/8)) (node L i))^j) (L+1)).trans
          (polyMoment L x _ (by omega))
      rw [hj, pow_mul (0:ℝ),show (0:ℝ)^2=0 by norm_num,← e]
      apply sum_congr rfl
      intro i _
      rw [pow_mul,pow_mul,neg_sq,hd]
      ring
    · rw [hj, zero_pow (by omega : 2*j+1 ≠ 0)]
      apply sum_eq_zero
      intro i _
      rw [pow_succ,pow_succ,pow_mul,pow_mul,neg_sq]
      ring

#print axioms outer
end
end Pri
