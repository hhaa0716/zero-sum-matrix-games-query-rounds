import V2Nodes
namespace Pri
open Finset Polynomial
noncomputable section

theorem combined {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : ι → ℝ) (ha : Function.Injective a) (hs : ∀ i,-16 ≤ a i ∧ a i ≤ -8)
    (b w : κ → ℝ) (hb : ∀ j, 32 ≤ |b j|) (L : ℕ)
    (h : ∀ P : Polynomial ℝ, P.natDegree ≤ L → ∑ j, w j * P.eval (b j) = P.eval 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ L) :
    (∑ i, ((Lagrange.basis univ a i).eval 0 - ∑ j, (w j / ∏ k, (1 - b j / a k)) *
      (Lagrange.basis univ a i).eval (b j)) * P.eval (a i)) +
      (∑ j, (w j / ∏ k, (1 - b j / a k)) * P.eval (b j)) = P.eval 0 := by
  let A := Lagrange.nodal univ a
  let Q := P /ₘ A
  let R := P %ₘ A
  let V (j : κ) := w j / ∏ k, (1 - b j / a k)
  have m : A.Monic := Lagrange.nodal_monic
  have d : Q.natDegree ≤ L := by
    unfold Q
    rw [natDegree_divByMonic _ m]
    omega
  have decomp (t : ℝ) : R.eval t + A.eval t * Q.eval t = P.eval t := by
    rw [←eval_mul,←eval_add,show R + A * Q = P from modByMonic_add_div _ _]
  have interp : R = Lagrange.interpolate univ a (fun i => P.eval (a i)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ ha.injOn
    · rw [← Lagrange.degree_nodal (v:=a)]
      exact degree_modByMonic_lt _ m
    · intro i hi
      have step := decomp (a i)
      rw [show A.eval (a i) = 0 from Lagrange.eval_nodal_at_node hi,zero_mul,add_zero] at step
      exact step
  have ev (t : ℝ) : ∑ i, (Lagrange.basis univ a i).eval t * P.eval (a i) = R.eval t := by
    rw [interp, Lagrange.interpolate_apply, eval_finsetSum]
    exact sum_congr rfl fun i _ => by rw [eval_mul,eval_C,mul_comm]
  have coeff (j : κ) : V j * A.eval (b j) = A.eval 0 * w j := by
    have den : A.eval (b j) ≠ 0 := by
      apply Lagrange.eval_nodal_not_at_node
      intro i _ e
      have e' := hb j
      rw [e, abs_of_neg (by linarith [(hs i).2] : a i < 0)] at e'
      linarith [(hs i).1]
    have eq : A.eval (b j) = A.eval 0 * ∏ k, (1-b j/a k) := by
      unfold A
      rw [Lagrange.eval_nodal,Lagrange.eval_nodal,←prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have hn : a i ≠ 0 := by linarith [(hs i).2]
      field_simp
      ring
    rw [eq] at den ⊢
    have hn := right_ne_zero_of_mul den
    unfold V
    field_simp
  have inner :
      ∑ i, (∑ j, V j * (Lagrange.basis univ a i).eval (b j)) * P.eval (a i) =
      ∑ j, V j * R.eval (b j) := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [←ev,mul_sum]; simp only [mul_assoc]
  have outer : ∑ j, V j * P.eval (b j) =
      (∑ j, V j * R.eval (b j)) + A.eval 0 * Q.eval 0 := by
    rw [← h Q d, mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [←decomp,mul_add,←mul_assoc,coeff,mul_assoc]
  simp only [sub_mul,sum_sub_distrib]
  rw [ev,inner,outer]
  linarith only [decomp 0]

#print axioms combined
end
end Pri
