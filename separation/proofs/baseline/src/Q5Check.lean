import Q5Aim
import Q5Moments
import Q5Chain

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

variable {b L P Q G w : ℝ} {ℓ : ℕ}
def fee (G P Q : ℝ) (y : Bool) :=
  if y then P*mark (G ≤ 1/4) else Q*mark (3/4<G)

def allowance (G P Q w b L : ℝ) :=
  P*shrink L + Q*(2*shrink b) + w*(if G ≤ 1/4 then b else 3*L-b)

theorem last_fee [Fintype I] {p : I → ℝ} (hp : Prob p)
    (pp : 0≤P) (qp : 0≤Q) (wp : 0≤w)
    (h : b≤L) (h' : L≤2*b) (y : I → Prop)
    (hl : G≤1/4 → E p (fun i => mark (y i)) ≤ shrink L)
    (hu : 3/4<G → E p (fun i => mark (¬ y i)) ≤ shrink L) :
    E p (fun i => fee G P Q (decide (y i))) + w*L/4 ≤ allowance G P Q w b L := by
  have lp := shrink_pos L
  have bl := shrink_anti h
  have a : E p (fun i => fee G P Q (decide (y i))) ≤ P*shrink L + Q*shrink L := by
    have eq (i : I) : fee G P Q (decide (y i)) =
        P*mark (G≤1/4 ∧ y i)+Q*mark (3/4<G ∧ ¬y i) := by
      by_cases v : y i <;> simp [fee,v,mark]
    simp only [eq]
    rw [E_add,E_mul,E_mul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ pp
      by_cases lo : G≤1/4
      · simpa only [lo,true_and] using hl lo
      simp only [lo,false_and,mark,if_false,E_const hp,lp.le]
    apply mul_le_mul_of_nonneg_left _ qp
    by_cases hi : 3/4<G
    · simpa [hi] using hu hi
    simp [hi,mark,E_const hp,lp.le]
  unfold allowance
  split <;> nlinarith [mul_le_mul_of_nonneg_left bl qp]

theorem grows (hb : 1≤b) (h : 2*b<L) :
    2*b ≤ min L (exp b) ∧ 2*shrink (min L (exp b)) ≤ shrink b ∧
    min L (exp b)*shrink b ≤ b/2 := by
  have f : 2*b ≤ exp b := by
    have z := add_one_le_exp (b/2)
    rw [show b=b/2+b/2 by ring] -- both sides
    rw [exp_add]
    nlinarith [sq_nonneg (b/2-1)]
  have le := le_min h.le f
  have two : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine ⟨le,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right two (shrink_pos _).le)
    rw [shrink,shrink,←exp_add,exp_le_exp];linarith
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right L (exp b)) (shrink_pos _).le)
  rw [shrink,←exp_add,show b + -2*b= -b by ring,exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp b]

theorem early_fee [Fintype I] {p : I → ℝ} (hp : Prob p)
    (pp : 0≤P) (qp : 0≤Q) (wp : 0≤w) (hb : 1≤b) (h : 2*b<L)
    (y : I → Prop) (hl : G≤1/4 → E p (fun i => mark (y i)) ≤ shrink b)
    (hu : 3/4<G → E p (fun i => mark (¬ y i)) ≤ shrink b) :
    E p (fun i => if decide (y i) then allowance G P Q w (min L (exp b)) L
      else fee G P Q false) + w*b/4 ≤ allowance G P Q w b L := by
  let a := min L (exp b)
  have aL : a≤L := min_le_left _ _
  obtain ⟨lo,sh,fast⟩ := grows hb h
  change 2*b≤a at lo
  change 2*shrink a≤shrink b at sh
  change a*shrink b≤b/2 at fast
  have bp := shrink_pos b
  have pL := mul_nonneg pp (shrink_pos L).le
  have qa := mul_nonneg qp (shrink_pos a).le
  have qb := mul_nonneg qp bp.le
  have qs := mul_le_mul_of_nonneg_left sh qp
  by_cases small : G ≤ 1/4
  · have hmid : E p (fun i => if decide (y i) then allowance G P Q w a L else fee G P Q false)
        ≤ P*shrink L + Q*(2*shrink a) + w*a*shrink b := by
      apply le_trans (b:=E p (fun i => P*shrink L + Q*(2*shrink a) + w*a*mark (y i)))
      · apply E_mono hp
        intro i
        have nn : ¬3/4<G := by linarith
        by_cases hh : y i
        · simp only [hh,decide_true,if_true,allowance,small,mark,mul_one,le_refl]
        simp [hh,fee,nn,mark]
        linarith
      rw [E_add,E_const hp,E_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hl small)
        (mul_nonneg wp (by linarith)))
    conv_rhs => rw [allowance,if_pos small]
    change E p (fun i => if decide (y i) then allowance G P Q w a L else fee G P Q false) +
      _ ≤ _
    linarith [mul_le_mul_of_nonneg_left fast wp,mul_nonneg wp (show 0≤b by linarith)]
  have reject : E p (fun i => mark (3/4<G ∧ ¬ y i)) ≤ shrink b := by
    by_cases high : 3/4<G
    · simpa [high] using hu high
    simp [high,mark,E_const hp,bp.le]
  have w0 := mul_nonneg wp (show 0 ≤ 3*L-a by linarith)
  have hmid : E p (fun i => if decide (y i) then allowance G P Q w a L else fee G P Q false)
      ≤ allowance G P Q w a L + Q*shrink b := by
    apply le_trans (b:=E p (fun i => allowance G P Q w a L + Q*mark (3/4<G ∧ ¬ y i)))
    · apply E_mono hp
      intro i
      by_cases hh : y i
      · simp [hh,mark]
      have y0 : 0≤allowance G P Q w a L := by rw [allowance,if_neg small];linarith
      simpa [hh,fee,mark] using y0
    rw [E_add,E_const hp,E_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left reject qp)
  have cost : allowance G P Q w a L + Q*shrink b + w*b/4 ≤ allowance G P Q w b L := by
    rw [allowance,if_neg small,allowance,if_neg small]
    nlinarith
  exact (add_le_add_left hmid _).trans cost

#print axioms last_fee
#print axioms early_fee
end
end Review

