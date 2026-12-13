import M5Run
import Q5Run

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

variable [NeZero n]

def reserve (n K T : ℕ) (W : ℝ) := 2*n/(n:ℝ)^4 + 2/W^4 + T*stepLoss n K W

theorem fresh_energy (D u : Team n) (A : Board n) (hw : 1<W) (H : ℝ) (T K : ℕ) :
    fee W H T 0 D A (fresh u K) ≤ 2/W^4 := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have wp : 0 < W := by linarith
  have c : (D.card:ℝ)≤2*n := by
    have e := card_le_univ D
    simp only [Label,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at e
    exact_mod_cast e
  simp [fee,energy,bank,aSum,bSum,upper,lower,fresh]
  field_simp
  linarith

theorem remaining (n K T : ℕ) (hw : 1<W) : 0 ≤ reserve n K T W := by
  have := delta n K hw
  unfold reserve; positivity

theorem fixed (P : Policy n J K) (N : ℕ) (D u : Team n) (hn : 2≤n) (hw : 1<W) (hh : 0<H)
    (hu : H≤W^8) (hp : 0<T) (hj : 0<J) (hk : 0<K) (op : Staged n T K)
    (base : ∀ b,(b,0) ∈ u) :
    Can (T*rounds P) (T*per P T N W D) (reserve n K T W)
      (fun a out => Cover T K H (board a) u → stop P T N W H D u a out) := by
  have h := run P N D hw hh hu hp hj hk op base T 0 (zero_add _) (fresh u K)
  intro w nn
  obtain ⟨R,c,r⟩ := h w nn
  refine ⟨R,?_⟩
  let x := fresh u K
  let p a := debt P T N W H D u 0 a x + T*stepLoss n K W
  let f a : ℝ := if stop P T N W H D u a (R.out a) then 0 else 1
  have z : E w (fun a => f a-p a) ≤ 0 := by rw [E_sub];exact sub_nonpos.mpr r
  have wp : 0<W := by linarith
  have d := delta n K hw
  have b : ∀ a, R.bad (T*per P T N W D)
      (fun l out => Cover T K H (board l) u → stop P T N W H D u l out) a ≤
      f a + reserve n K T W - p a := by
    intro a
    by_cases cv : Cover T K H (board a) u
    · have ok := start (D:=D) op hn cv
      have bound : debt P T N W H D u 0 a x ≤ 2*n/(n:ℝ)^4+2/W^4 := by
        have v := fresh_energy D u (board a) hw H T K
        have eq : Engine.loss x.I.W = 2*n/(n:ℝ)^4 := Channel.loss_one n
        by_cases l : fee W H T 0 D (board a) x<1
        · have g : Pass P T N W H D u 0 a x := ⟨.first,ok,l⟩
          rw [debt,if_pos g,eq]
          exact (min_le_right ..).trans (add_le_add le_rfl v)
        · exact debt_le.trans ((le_of_not_gt l).trans (v.trans (le_add_of_nonneg_left
            (by positivity))))
      simp only [Plan.bad,c a,cv,true_implies,true_and,f,p,reserve]
      linarith
    · have full : ¬Pass P T N W H D u 0 a x := fun g => cv g.hist.seen.valid
      have no : ¬stop P T N W H D u a (R.out a) := fun g => cv g.2.2.hist.seen.valid
      simp only [Plan.bad,c a,cv,false_implies,true_and,if_true,f,no,if_false,p,debt,
        if_neg full,reserve]
      linarith only [show 0 ≤ 2*n/(n:ℝ)^4 by positivity,show 0≤2/W^4 by positivity]
  have v := sum_le_sum (s:=univ) fun a _ => mul_le_mul_of_nonneg_left (b a) (nn a)
  apply v.trans
  unfold E at z
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←sum_mul] at z ⊢
  linarith only [z]

#print axioms fixed
end
end Review.Scan
