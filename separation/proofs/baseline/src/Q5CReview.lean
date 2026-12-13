import Q5Single

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

variable {D ℓ l j a : ℕ} {f w z x y H : ℝ} 
namespace Timed

def feeCost (V G w : ℝ) := if 3/4<G then V*w else 0

theorem reviewRange {V : ℝ} (vp : 0≤V) (hc : 0≤c) (hb : 1≤b) (hL : b≤L) (hJ : 0<J) (hK : 0<K)
    (i : Label n) (hr : r<j) (F : ℕ → Path n K) (Z : ℕ → ℝ)
    (S : Grid n J → Prop) (z : ∀ a,S a → ∀ l<j, center (board a) (F l) = Z l)
    (w : Grid n J → ℝ) (pp : 0≤P) (ww : ∀ a,0 ≤ w a)
    (steps : RoundBudget.star L+1 < RoundBudget.star b + k) :
    On S k c (fun a => let G := tally (board a) F i r j;
                         allowance G P (feeCost V G (w a)) (batchLoss c (j-r)) b L)
      (fun a => let G := tally (board a) F i r j;
                fee G P (feeCost V G (w a))) := by
  let ℓ := j-r
  have lp : 0<ℓ := by unfold ℓ;omega
  let z₀ := ∑ j ∈ Ico r j,level (Z j) i
  let A := fun l : Fin ℓ × Fin K => F (r+l.1.val) l.2
  let p := Bandit.tensor (uniform ℓ) (uniform K)
  have hp : Prob p := Bandit.pt (uniform_prob lp) (uniform_prob hK)
  let G := fun a : Grid n J => ℓ*E p (fun j => score (board a) (A j) i)-z₀
  have eq (a) (ha : S a) : G a = tally (board a) F i r j := by
    have term (u) (hj : u ∈ Ico r j) :
        dev (board a) (F u) i =
        E (uniform K) (fun l => score (board a) (F u l) i)-level (Z u) i := by
      rw [dev,z a ha u (mem_Ico.mp hj).2]
    unfold G p tally
    rw [Bandit.prodE,uniform_sum,mul_div_cancel₀ _ (by positivity : (ℓ:ℝ)≠0)]
    rw [sum_congr rfl term,sum_sub_distrib]
    congr 1
    rw [sum_Ico_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  have nn (a) : 0≤feeCost V (G a) (w a) := by
    have := ww a
    unfold feeCost
    split <;> positivity
  have r := review hp hc lp hb hL z₀ A i hJ _ pp nn G (fun _ => rfl) (Or.inr steps)
  apply (r.onDomain S).convert id
  intro a ha y
  simp only [eq a ha,id_eq,le_refl,ℓ]


def waitRisk (C G W x d : ℝ) := max 0 C + 64*(G-x)^2 + d + max 0 (W-3/4)
def finalRisk (D z : ℝ) := max 0 (D-z-7)

theorem clearance {C G W z : ℝ} (hi : x ≤ 2) (hz : 0 ≤ z) {v : ℝ} (hu : v≤1) :
    finalRisk (C+G+(W+v)) z ≤ max 0 C + 64*(G-x)^2 + max 0 (W-3/4) := by
  have major : G ≤ 3+64*(G-x)^2 := by nlinarith [sq_nonneg (G-x-1),sq_nonneg (G-x)]
  apply max_le
  · positivity
  linarith [le_max_right (0:ℝ) C,le_max_right (0:ℝ) (W-3/4)]

theorem long_risk {C G W z : ℝ} (lo : 1<x) (hi : x≤2) (hz : 0≤z)
    (ww : 0≤w) (hd : 0≤d) (du : d≤1) (rare : 12*shrink b ≤ d)
    (ok : Bool) :
    w*(if ok then finalRisk (C+G+W) z else max 0 (C+G+W)+d) +
      feeCost 6 G w*(2*shrink b) ≤
    w*waitRisk C G W x d + if ok then 0 else feeCost 6 G w*mark (3/4<G) := by
  have a : finalRisk (C+G+W) z ≤ max 0 C + 64*(G-x)^2 + max 0 (W-3/4) := by
    simpa only [add_zero] using clearance (C:=C) (G:=G) (W:=W) hi hz (v:=0) zero_le_one
  have e : max 0 (C+G+W)+d ≤ max 0 C + 64*(G-x)^2 + max 0 (W-3/4) +
      (if 3/4<G then 6 else d) := by
    have m := le_max_right (0:ℝ) C
    have n := le_max_right (0:ℝ) (W-3/4)
    have p := le_max_left (0:ℝ) C
    have q := le_max_left (0:ℝ) (W-3/4)
    apply le_sub_iff_add_le.mp
    split
    · apply max_le <;> nlinarith [sq_nonneg (G-x-1),sq_nonneg (G-x)]
    · apply max_le <;> nlinarith [sq_nonneg (G-x+1/4),sq_nonneg (G-x)]
  have a' := mul_le_mul_of_nonneg_left a ww
  have e' := mul_le_mul_of_nonneg_left e ww
  have r := mul_le_mul_of_nonneg_left rare ww
  have n := mul_nonneg ww hd
  by_cases y : 3/4<G <;> cases ok <;>
    simp only [feeCost,waitRisk,mark,y,if_true,if_false,Bool.false_eq_true] at * <;> linarith

#print axioms reviewRange
#print axioms long_risk
end Timed
end
end Review

