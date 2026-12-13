import M5Expenses
import M5Decode

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

open Filter BinaryReduction.WholeWindow

def error (n : ℕ) := 4010/log n
def live (n T : ℕ) := 9000*n*T^2*log (Fine.W n T)
def dense (n T : ℕ) := 10000*n*T^2*log (2*n:ℝ)

theorem vanishing : Tendsto error atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

variable {α : ℝ}
theorem light_algorithm [NeZero n] (hs : (n:ℝ)^(-α)≤s) (_hu : s<1) (p : Pool n (time s) α)
    (D : InputClass) :
    Solves n D (time s*4097) (live n (time s)) (error n) (Batch2.success s) := by
  have v := p.pos
  have hp := p.ht
  have np := NeZero.pos n
  have sp : 0<s := lt_of_lt_of_le (by positivity) hs
  have base := p.load
  have lp := Real.log_pos p.wl1
  apply compile (time s) (size n (time s)) _ p.ht p.kl sp (Nat.le_ceil _)
    _ (p.workAll 0) (by positivity) _ p.prob _ D
  intro J hj
  exact alone (Fine.slots n) univ p.hn p.wl1 v (min_le_left ..) p.ht hj p.kl base.1 base.2 p.room

theorem dense_algorithm [NeZero n] (hs : (n:ℝ)^(-(1/2:ℝ))≤s)
    (hn : 2 ≤ n) (hl : 100 ≤ log n) (small : 100*log n ≤ (n:ℝ)^((1:ℝ)/80)) (hu : s<1)
    (D : InputClass) :
    Solves n D (time s*4097) (dense n (time s)) (error n) (Batch2.success s) := by
  have v : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have np := NeZero.pos n
  have sp : 0<s := lt_of_lt_of_le (by positivity) hs
  obtain ⟨ht,up,_,_⟩ := at_time v hs hu
  let T := time s
  let k := size n T
  have l : 10 ≤ log n := by linarith
  have lp : 0 < log (2*n:ℝ) := Real.log_pos (by linarith)
  have q := staged l ht small up
  have hK := (stage_length l ht).1
  let W := Fine.W n T
  have a : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have low : T*log n ≤ W := by
    unfold W Fine.W
    rw [log_mul (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (log_nonneg (by norm_num)))
      (Nat.cast_nonneg _)
  have b : log n ≤ W := (le_mul_of_one_le_left (by linarith) a).trans low
  have wh : 1<W := by linarith
  have z : 0 < log n := by linarith
  have g : (T:ℝ) ≤ W := (le_mul_of_one_le_right (by positivity) (by linarith : 1≤log n)).trans low
  have big : 2*n/(n:ℝ)^4 ≤ 2*(1/log n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le z
      (show log n ≤ n by linarith [log_le_sub_one_of_pos (show 0<(n:ℝ) by positivity)])) (by norm_num))
    field_simp
    exact one_le_pow₀ v
  have r : 2/W^4+T*price W ≤ 5/log n := by
    have wp : 0<W := by linarith
    unfold price
    field_simp
    have d := mul_le_mul (show 2+T*3 ≤ 5*W by linarith) b z.le (by positivity)
    linarith only [pow_le_pow_right₀ wh.le (by decide : (2:ℕ)≤4),d]
  have ee : reserve n k T W ≤ error n := by
    have y : (T:ℝ)*stageRisk n k ≤ 4000/log n := cheap l v small ht up
    unfold reserve error stepLoss
    simp only [div_eq_mul_inv] at big r y ⊢
    linarith only [big,r,y,inv_pos.mpr z]
  have c : T*per (none n 0 k) T (2*n) W ∅ ≤ dense n T := by
    have uw : (size n T:ℝ) ≤ 2500*T*log n := (stage_length l ht).2.2
    have b1 : 2*(n:ℝ)+1 ≤ 3*n := by linarith
    have dl : Engine.stageCost n T k (2*n) ≤ 10000*n*T*log n := by
      unfold Engine.stageCost k;push_cast
      have j := mul_le_mul b1 uw (Nat.cast_nonneg _) (by positivity)
      linarith only [j,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)*T),
        show 0 ≤ (n:ℝ)*T by positivity]
    simp only [per,none,card_empty,Nat.cast_zero,mul_zero,add_zero,dense]
    apply (mul_le_mul_of_nonneg_left dl (Nat.cast_nonneg T)).trans
    rw [log_mul (by norm_num) (by positivity)]
    linarith only [mul_nonneg (by positivity : 0≤(n:ℝ)*T^2) (log_nonneg (by norm_num : (1:ℝ)≤2))]
  apply compile T k _ ht hK sp (Nat.le_ceil _) _ c (by unfold dense; positivity) _ ee _ D
  intro J hj
  exact full hn wh ht hj hK q

theorem theorem6 (_ha : 0<α) (hu : α<1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-(1/2:ℝ))≤s → s<1 →
      let T := time s
      ((T*4097:ℕ):ℝ) ≤ 270000/s ∧
      ∀ D : InputClass, Solves n D (T*4097)
        (if (n:ℝ)^(-α)≤s then 40000000*n/s^2*log (Fine.W n T) else dense n T)
        (error n) (Batch2.success s) := by
  filter_upwards [pools hu, eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (100:ℝ)),
    Matched.dominates (by norm_num : (0:ℝ)<1/80) (by norm_num : (0:ℝ)<100)]
      with n pool hn hl small
  intro _ s hs hs'
  have np := NeZero.pos n
  have sp : 0<s := lt_of_lt_of_le (by positivity) hs
  have v : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have l := (at_time v hs hs').2.2.1
  constructor
  · push_cast
    field_simp at l ⊢
    linarith
  intro D
  split
  · rename_i g
    have p := pool s g hs'
    have u : live n (time s) ≤ 40000000*n/s^2*log (Fine.W n (time s)) := by
      have w := pow_le_pow_left₀ (Nat.cast_nonneg _) l 2
      rw [div_pow] at w
      unfold live
      apply mul_le_mul_of_nonneg_right _ (log_nonneg p.wl1.le)
      apply (mul_le_mul_of_nonneg_left w (by positivity : 0≤9000*(n:ℝ))).trans
      field_simp;norm_num
    obtain ⟨Ω,fi,z,μ,pr,sg,ask,out,h⟩ := light_algorithm g hs' p D
    let := z
    exact ⟨Ω,fi,z,μ,pr,sg,ask,out,fun A hA =>
      ⟨fun i => ⟨((h A hA).1 i).1,((h A hA).1 i).2.trans u⟩,(h A hA).2⟩⟩
  · exact dense_algorithm hs hn hl small hs' D

#print axioms theorem6
#print axioms vanishing
end
end Review.Scan
