import V2Nodes

namespace Matched
open Polynomial.Chebyshev Finset Real
noncomputable section

abbrev Idx (L : ℕ) := Option (Fin (L+1))

/-- The isolated zero is none. The other labels are Chebyshev nodes.
All priors are stated on a single, finite state space. -/
structure Pair (L : ℕ) (s B ε : ℝ) where
  b : Idx L → ℝ
  p : Idx L → ℝ
  q : Idx L → ℝ
  zero : b none = 0
  absent : p none = 0
  heavy : ε ≤ q none
  lo : ∀ i, -(B*s) ≤ b i
  hi : ∀ i : Fin (L+1), b (some i) ≤ -8*s
  nonnegP : ∀ i, 0 ≤ p i
  nonnegQ : ∀ i, 0 ≤ q i
  normP : ∑ i, p i = 1
  normQ : ∑ i, q i = 1
  matched : ∀ k ≤ L, ∑ i, p i * b i ^ k = ∑ i, q i * b i ^ k

theorem span_pos {x : ℝ} (hx : 1 < x) : 0 < span x := by
  unfold span stretch
  have : 0 < x-1 := by linarith
  have : 0 < x+1 := by linarith
  positivity

theorem construct (L : ℕ) {v s : ℝ} (hv : 0 < v) (hs : 0 < s) {ε : ℝ}
    (hε : ε ≤ 1/exp (L*v)) : Nonempty (Pair L s (span (cosh v)) ε) := by
  let x := cosh v
  have hx : 1 < x := (one_lt_cosh (x:=v)).mpr hv.ne'
  let a : Fin (L+1) → ℝ := fun i => weight L x i.val
  let f : Fin (L+1) → ℝ := fun i => bias x s (node L i.val)
  let b : Idx L → ℝ := fun i => i.elim 0 f
  let u : Idx L → ℝ := fun i => i.elim 0 (fun j => max (a j) 0)
  let z : Idx L → ℝ := fun i => i.elim 1 (fun j => max (-a j) 0)
  have hu (i) : 0 ≤ u i := by cases i <;> simp [u]
  have hz (i) : 0 ≤ z i := by cases i <;> simp [z]
  have diff (t : ℝ) : max t 0 - max (-t) 0 = t := by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h,max_eq_left (by linarith)];ring
    · rw [max_eq_left h,max_eq_right (by linarith)];ring
  have he (k : ℕ) (hk : k ≤ L) :
      ∑ i, u i * (b i)^k = ∑ i, z i * (b i)^k := by
    have hm : (∑ i : Fin (L+1), a i * (f i)^k) = (0:ℝ)^k := by
      exact (Fin.sum_univ_eq_sum_range (fun i => weight L x i * (bias x s (node L i))^k)
        (L+1)).trans (polyMoment L x s hk)
    rw [← sub_eq_zero,← sum_sub_distrib,Fintype.sum_option]
    simp only [u,z,b,Option.elim_none,Option.elim_some,zero_mul,one_mul,← sub_mul,diff,hm]
    ring
  let M := ∑ i, u i
  have me : M = ∑ i, z i := by simpa [M] using he 0 (Nat.zero_le _)
  have hm : 0 < M := by
    rw [me,Fintype.sum_option]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hz _)
  have cap : M ≤ exp (L*v) := by
    unfold M
    rw [Fintype.sum_option]
    change 0 + (∑ i : Fin (L+1), max (a i) 0) ≤ _
    rw [zero_add]
    refine le_trans (sum_le_sum (fun i _ => max_le (le_abs_self (a i)) (abs_nonneg (a i)))) ?_
    exact (Fin.sum_univ_eq_sum_range (fun i => |weight L x i|) (L+1)).le.trans (variation L hv)
  refine ⟨⟨b,fun i => u i/M,fun i => z i/M,rfl,zero_div M,
    hε.trans (one_div_le_one_div_of_le hm cap),?_,?_,
    fun i => div_nonneg (hu i) hm.le,fun i => div_nonneg (hz i) hm.le,?_,?_,?_⟩⟩
  · intro i
    cases i with
    | none => exact neg_nonpos.mpr (mul_pos (span_pos hx) hs).le
    | some i => exact (bias_mem hx hs node_mem_Icc).1
  · intro i; exact (bias_mem hx hs node_mem_Icc).2
  · simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ hm.ne'
  · simp only [div_eq_mul_inv,← sum_mul,← me,mul_inv_cancel₀ hm.ne']
  · intro k hk
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul,he k hk]

/-- A fixed B depending only on δ, not on n or s. Choosing the exterior
point cosh (δ/41) avoids the inverse hyperbolic cosine estimate. -/
theorem matched_priors {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (s : ℝ), 1 ≤ log n → 0 < s →
      Nonempty (Pair ⌈40*log n⌉₊ s B (1 / (n:ℝ)^δ)) := by
  let v := δ/41
  have hv : 0 < v := by unfold v; positivity
  refine ⟨span (cosh v),span_pos ((one_lt_cosh (x:=v)).mpr hv.ne'),?_⟩
  intro n s hn hs
  have hn0 : 0 < (n:ℝ) := by
    by_contra! h
    have : (n:ℝ) = 0 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [this,log_zero] at hn
    linarith
  apply construct _ hv hs
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [Real.rpow_def_of_pos hn0]
  apply exp_le_exp.mpr
  have hc : (⌈40*log n⌉₊:ℝ) ≤ 41*log n := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 40*log n by linarith)]
  exact (mul_le_mul_of_nonneg_right hc hv.le).trans_eq (by unfold v;ring)

#print axioms construct
#print axioms matched_priors
end
end Matched

