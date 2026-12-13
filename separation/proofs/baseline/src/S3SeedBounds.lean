import Z3Play

/-! Independent uniform seed coordinates hit any large fixed set with
high probability. The estimate is strong enough to union-bound every
action sequence, including its Boolean decisions. -/
namespace Thin
open Finset Batch2 Real Lot BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

def lawLabel (n : ℕ) (_ : Label n) : ℝ := (2*(n:ℝ))⁻¹

theorem probLabel : Prob (lawLabel n) := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨fun _ => by unfold lawLabel;positivity,?_⟩
  simp only [lawLabel,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

def lawSeed := Lot.family (fun _ : Fin P.L => lawLabel n)
theorem probSeed : Prob (lawSeed P) := Lot.family_prob (fun _ => probLabel)

theorem unseen_one (U : Finset (Label n)) :
    (∑ i, if i ∈ U then (0:ℝ) else lawLabel n i) = 1-U.card/(2*(n:ℝ)) := by
  have one (i : Label n) : (if i ∈ U then 0 else lawLabel n i) =
      lawLabel n i - (if i ∈ U then lawLabel n i else 0) := by
    split <;> simp
  simp only [one,sum_sub_distrib,probLabel.2,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [lawLabel,sum_const,nsmul_eq_mul,div_eq_mul_inv]

def avoided (U : Finset (Label n)) (u : Seed P) := ∀ i ∈ U, initial P u i = false

theorem avoid_fixed (U : Finset (Label n)) :
    E (lawSeed P) (fun u => if avoided P U u then 1 else 0) ≤
      exp (-(P.L:ℝ) * (U.card/(2*(n:ℝ)))) := by
  let m := fun i => if i ∈ U then (0:ℝ) else lawLabel n i
  have nn (i : Label n) : 0 ≤ m i := ite_nonneg le_rfl (probLabel.1 i)
  have single : ∑ i, m i = 1-U.card/(2*(n:ℝ)) := unseen_one U
  calc
    _ ≤ ∑ u : Seed P, ∏ t, m (u t) := by
      apply sum_le_sum
      intro u _
      dsimp only
      split
      · rename_i e
        have ne (t : Fin P.L) : u t ∉ U := by
          intro h
          have b := e _ h
          simp [initial,show u t ∈ Set.range u from ⟨t,rfl⟩] at b
        rw [mul_one]
        unfold lawSeed Lot.family
        apply le_of_eq
        apply prod_congr rfl
        intro t _
        exact (if_neg (ne t)).symm
      · rw [mul_zero]
        exact prod_nonneg (fun t _ => nn _)
    _ = (1-U.card/(2*(n:ℝ))) ^ P.L := by
      rw [← Fintype.prod_sum (fun _ : Fin P.L => m)]
      simp only [single,prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := by
      have low : 0 ≤ 1-U.card/(2*(n:ℝ)) := single ▸ sum_nonneg (fun i _ => nn i)
      have le := pow_le_pow_left₀ low
        (show 1-U.card/(2*(n:ℝ)) ≤ exp (-(U.card/(2*(n:ℝ)))) by
          linarith [Real.add_one_le_exp (-(U.card/(2*(n:ℝ))))]) P.L
      rwa [← Real.exp_nat_mul,mul_neg,← neg_mul] at le

theorem avoid_large (U : Finset (Label n)) (large : (M:ℝ)^4 ≤ U.card) :
    E (lawSeed P) (fun u => if avoided P U u then 1 else 0) ≤ exp (-((M:ℝ)^3)/2) := by
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  apply (avoid_fixed P U).trans
  apply Real.exp_monotone
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  have q := mul_le_mul P.lo large (by positivity) (Nat.cast_nonneg _)
  nlinarith only [q,mul_le_mul_of_nonneg_left P.pm (show 0 ≤ (n:ℝ)*M^3 by positivity)]

omit [NeZero n] in
include P in
theorem path_count :
    (Fintype.card (Fin M → Act n):ℝ) * exp (-((M:ℝ)^3)/2) ≤ 1/16 := by
  have m : 4096 ≤ (M:ℝ) := P.m
  have mp : 0 < (M:ℝ) := by linarith
  have n2 : (2:ℝ) ≤ n := by
    apply le_trans _ P.size
    exact le_trans (by norm_num : (2:ℝ) ≤ 2^6)
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have np : 0 < (n:ℝ) := by linarith
  have base : (n:ℝ)*n*2 ≤ exp (3*log n) := by
    rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log np]
    nlinarith [mul_le_mul_of_nonneg_left n2 (sq_nonneg (n:ℝ))]
  have card : (Fintype.card (Fin M → Act n):ℝ) ≤ exp ((M:ℝ) * (3*log n)) := by
    rw [Real.exp_nat_mul]
    simpa only [Act,Cell,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
      Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using pow_le_pow_left₀ (by positivity) base M
  apply (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  have e : (M:ℝ)*(3*log n) + -((M:ℝ)^3)/2 ≤ -16 := by
    have ms : 1 ≤ (M:ℝ)^2 := by nlinarith
    nlinarith only [ms,mul_le_mul_of_nonneg_left P.lg mp.le,
      mul_le_mul_of_nonneg_left m (sq_nonneg (M:ℝ))]
  apply (Real.exp_monotone e).trans
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 16])

#print axioms avoid_fixed
#print axioms avoid_large
#print axioms path_count
end
end Thin
