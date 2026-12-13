import Q5Meter
import Q5On
import Q5Review

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

def feeHigh (G w : ℝ) := if 3/4<G then 4*w else 0

theorem review_past (hc : 0≤c) (hb : 1≤b) (hL : b≤L) (hJ : 0<J) (hK : 0<K)
    (i : Label n) (v : Meter t) (F : ℕ → Path n K) (Z : ℕ → ℝ)
    (S : Grid n J → Prop) (z : ∀ a,S a → ∀ j ≤ t, center (board a) (F j) = Z j)
    (w : Grid n J → ℝ) (pp : 0≤P) (ww : ∀ a,0 ≤ w a)
    (steps : RoundBudget.star L+1 < RoundBudget.star b + k) :
    On S k c (fun a => let G := tally (board a) F i v.start (t+1);
                         allowance G P (feeHigh G (w a)) (batchLoss c (t+1-v.start)) b L)
      (fun a => let G := tally (board a) F i v.start (t+1);
                fee G P (feeHigh G (w a))) := by
  let ℓ := t+1-v.start
  have vs := v.le
  have lp : 0<ℓ := by unfold ℓ;omega
  let z₀ := ∑ j ∈ Ico v.start (t+1),level (Z j) i
  let A := fun l : Fin ℓ × Fin K => F (v.start+l.1.val) l.2
  let p := Bandit.tensor (uniform ℓ) (uniform K)
  have hp : Prob p := Bandit.pt (uniform_prob lp) (uniform_prob hK)
  let G := fun a : Grid n J => ℓ*E p (fun j => score (board a) (A j) i)-z₀
  have eq (a) (ha : S a) : G a = tally (board a) F i v.start (t+1) := by
    have term (j) (hj : j ∈ Ico v.start (t+1)) :
        dev (board a) (F j) i =
        E (uniform K) (fun l => score (board a) (F j l) i)-level (Z j) i := by
      rw [dev,z a ha j (Nat.le_of_lt_succ (mem_Ico.mp hj).2)]
    unfold G p tally
    rw [Bandit.prodE,uniform_sum,mul_div_cancel₀ _ (by positivity : (ℓ:ℝ)≠0)]
    rw [sum_congr rfl term,sum_sub_distrib]
    congr 1
    rw [sum_Ico_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  have nn (a) : 0≤feeHigh (G a) (w a) := by
    have := ww a
    unfold feeHigh
    split <;> positivity
  have r := review hp hc lp hb hL z₀ A i hJ _ pp nn G (fun _ => rfl) (Or.inr steps)
  apply (r.onDomain S).convert id
  intro a ha y
  simp only [eq a ha,id_eq,le_refl,ℓ]

theorem hot_inc (A : Board n) (F : ℕ → Path n K) (i : Label n) :
    i ∈ hot t A F → i ∈ hot (t+1) A F := by
  intro h
  obtain ⟨r,j,hr,hj,y⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,r,j,hr,Nat.le_succ_of_le hj,y⟩

#print axioms review_past
end
end Review

