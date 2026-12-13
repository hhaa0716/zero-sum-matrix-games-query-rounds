import V2Nodes
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Chebyshev nodes in the near (negative) interval and a basis quotient. -/
namespace Pri
open Polynomial Polynomial.Chebyshev Finset Real Matched
noncomputable section

theorem near (d : ℕ) :
    ∃ a : Fin (d+1) → ℝ, Function.Injective a ∧
      (∀ i, -16 ≤ a i ∧ a i ≤ -8) ∧
      (∑ i, |(Lagrange.basis Finset.univ a i).eval 0|) ≤ Real.exp (2*(d:ℝ)) := by
  let c := cosh 2
  have hc : 3 ≤ c := by
    have ee : 6 ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
      nlinarith [exp_one_gt_d9]
    unfold c
    rw [Real.cosh_eq]
    linarith [exp_pos (-2)]
  have h : 1 < c := by linarith
  let a := fun i : Fin (d+1) => bias c 1 (node d i.val)
  have sp : 0 < stretch c := div_pos (by norm_num) (by linarith)
  have inj : Function.Injective a := by
    intro i j hij
    apply Fin.ext
    apply (strictAntiOn_node d).injOn (mem_range.mpr i.isLt) (mem_range.mpr j.isLt)
    simp only [a, bias, mul_one] at hij
    exact sub_left_inj.mp (mul_left_cancel₀ sp.ne' hij)
  have span_le : Matched.span c ≤ 16 := by
    unfold Matched.span stretch
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < c - 1)]
    linarith
  refine ⟨a, inj, ?_, ?_⟩
  · intro i
    obtain ⟨lo,hi⟩ := bias_mem h (by norm_num : (0:ℝ) < 1)
      (node_mem_Icc (n:=d) (i:=i.val))
    unfold a
    constructor <;> linarith
  have eq (i : Fin (d+1)) :
      (Lagrange.basis univ a i).eval 0 = weight d c i.val := by
    unfold weight Lagrange.basis
    simp only [Lagrange.basisDivisor,eval_prod,eval_mul,eval_sub,eval_C,eval_X]
    refine prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_erase.mpr ⟨fun e => (mem_erase.mp hj).1 (Fin.ext e),
        mem_range.mpr j.isLt⟩
    · intro x _ y _ e; exact Fin.ext e
    · intro b hb
      obtain ⟨ne,mb⟩ := mem_erase.mp hb
      exact ⟨⟨b,mem_range.mp mb⟩, mem_erase.mpr
        ⟨fun e => ne (congrArg Fin.val e),mem_univ _⟩, rfl⟩
    · intro j _
      have e1 : a i - a j = stretch c * (node d i.val - node d j.val) := by
        unfold a bias; ring
      have e2 : 0 - a j = stretch c * (c - node d j.val) := by
        unfold a bias; ring
      rw [e1, e2, inv_mul_eq_div, inv_mul_eq_div, mul_div_mul_left _ _ sp.ne']
  simp_rw [eq]
  rw [mul_comm]
  exact (Fin.sum_univ_eq_sum_range (fun i => |weight d c i|) (d+1)).le.trans
    (variation d (by norm_num : (0:ℝ) < 2))

theorem lagrange_div {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (ha : Function.Injective a) (hs : ∀ i, -16 ≤ a i ∧ a i ≤ -8)
    (i : ι) (t : ℝ) (ht : 32 ≤ |t|) :
    |(Lagrange.basis Finset.univ a i).eval t / ∏ j, (1 - t / a j)| ≤
    |(Lagrange.basis Finset.univ a i).eval 0| := by
  have _inj := ha
  have an (j : ι) : a j ≠ 0 := by linarith [(hs j).2]
  have one (j : ι) : 1 ≤ |1 - t / a j| := by
    have hj : |a j| ≤ 16 := abs_le.mpr ⟨(hs j).1,by linarith [(hs j).2]⟩
    have ht' : 2 ≤ |t / a j| := by
      rw [abs_div, le_div_iff₀ (abs_pos.mpr (an j))]
      linarith
    rw [abs_sub_comm]
    exact le_trans (by rw [abs_one]; linarith : 1 ≤ |t / a j| - |(1:ℝ)|)
      (abs_sub_abs_le_abs_sub _ _)
  have eq : (Lagrange.basis univ a i).eval t =
      (Lagrange.basis univ a i).eval 0 * ∏ j ∈ univ.erase i, (1 - t / a j) := by
    unfold Lagrange.basis
    simp only [Lagrange.basisDivisor,eval_prod,eval_mul,eval_sub,eval_C,eval_X]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [mul_assoc]
    congr 1
    field_simp [an j]
    ring
  rw [eq, ← prod_erase_mul _ (fun j => 1 - t / a j) (mem_univ i)]
  have nn : ∏ j ∈ univ.erase i, (1 - t / a j) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    exact abs_pos.mp (lt_of_lt_of_le zero_lt_one (one j))
  rw [mul_comm _ (∏ j ∈ univ.erase i, (1 - t / a j)), mul_div_mul_left _ _ nn,abs_div]
  exact div_le_self (abs_nonneg _) (one i)

#print axioms near
#print axioms lagrange_div
end
end Pri

