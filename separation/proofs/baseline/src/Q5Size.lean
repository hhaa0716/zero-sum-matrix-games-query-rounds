import Q5Decode
import V2Scale

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Filter
variable {d L H : ℝ}

theorem oracle_size (hd : 0<d) (hu : d<1) (he : 0<e) :
    ∃ (r : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ (n J : ℕ), ∀ [NeZero n],
      0<J → ∃ M : ℕ, 0<M ∧ (M:ℝ) ≤ C*log m ∧ Oracle n J M m r (C*m*log m) e d := by
  obtain ⟨k,hk⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/8)
    (by norm_num)).eventually (gt_mem_nhds he) |>.exists
  let Z := 2097152/d^2
  have zp : 0<Z := by unfold Z;positivity
  let C := 1+Z+k*16386*Z
  have cl : 1 ≤ C := by
    have : 0 ≤ k*16386*Z := by positivity
    unfold C;linarith
  have logLim : Tendsto (fun m : ℕ => log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have powLim : Tendsto (fun m : ℕ => (m:ℝ)^(-(1:ℝ)/1000)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_div] using (tendsto_rpow_neg_atTop
      (by norm_num : 0 < (1:ℝ)/1000)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨k*(⌈(10:ℝ)^10/d⌉₊+1),C,cl,?_⟩
  filter_upwards [logLim.eventually (eventually_ge_atTop ((10:ℝ)^12)),
    powLim.eventually (gt_mem_nhds hd),eventually_ge_atTop (1:ℕ)] with m hl h hm
  intro n J nz hJ
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have lp : 0 < log m := by linarith
  let : NeZero m := ⟨by omega⟩
  obtain ⟨M,P,hη,mCap,mTime,_⟩ := blockStart pos hl hd hu h.le
  obtain ⟨B,bp,hG,rnds⟩ := blockLength P hd hu hl hη mTime
  let G := exp (2*P.η*B)
  have g1 : 1≤G := Real.one_le_exp (by have e := P.he;positivity)
  obtain ⟨K,δ,dl,du,low,loss,size⟩ := candidates pos hl (by linarith [P.m]) mCap g1 hG
  let U : BlockParam P := ⟨B,K,G,δ,bp,rfl,dl,du,low,loss,size⟩
  have mm : (M:ℝ) ≤ Z*log m := mTime.trans_eq (by unfold Z;ring)
  refine ⟨M,Nat.cast_pos.mp P.mp,mm.trans (mul_le_mul_of_nonneg_right
    (by unfold C;linarith [show 0 ≤ k*16386*Z by positivity]) lp.le),?_⟩
  intro u small
  have y := full_oracle ((blocks P U).full U.bp) hJ k u small
  have le : 3*⌈(M:ℝ)/B⌉₊ ≤ ⌈(10:ℝ)^10/d⌉₊ :=
    by exact_mod_cast rnds.trans (Nat.le_ceil _)
  apply (y.pad (Nat.mul_le_mul_left k (Nat.add_le_add_right le 1))).mono _ hk.le (fun _ _ => id)
  have bound : charge P ≤ 4096*m*M := by
    change 4096*m*P.p*M ≤ _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) P.pu)
      (Nat.cast_nonneg M)
  have h1 := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left mm (show 0 ≤ (k:ℝ)*m by positivity)
  unfold C
  linarith only [h1,h2,show 0 ≤ (m:ℝ)*log m by positivity,
    show 0 ≤ Z*m*log m by positivity]

theorem logs_fit : ∀ᶠ n : ℕ in atTop, (log n)^16 ≤ (n:ℝ) := by
  filter_upwards [Matched.dominates (δ:=1/16) (C:=1) (by norm_num) (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n h hn
  rw [one_mul] at h
  have le := pow_le_pow_left₀ (log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)) h 16
  rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/16*↑(16:ℕ)=1 by norm_num,
    Real.rpow_one] at le
  exact le

def slots (n : ℕ) := ⌈(n:ℝ)/log n⌉₊
def startCount (n : ℕ) := ⌈(n:ℝ)/(log n)^2⌉₊
def horizon (n : ℕ) := 4*log (log n)

theorem ceiling_near {x : ℝ} (h : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

theorem slots_lim : Tendsto slots atTop atTop := by
  have lg : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_atTop]
  intro b
  filter_upwards [lg.eventually (eventually_ge_atTop (1:ℝ)),logs_fit,lg.eventually (eventually_ge_atTop (b:ℝ))] with n h hn hb
  have p : 0<log n := by linarith
  have y : log n ≤ (n:ℝ)/log n := by
    rw [le_div_iff₀ p,←sq]
    exact (pow_le_pow_right₀ h (by decide : 2≤16)).trans hn
  exact (Nat.cast_le (α:=ℝ)).mp (hb.trans (y.trans (Nat.le_ceil _)))

#print axioms oracle_size
#print axioms slots_lim
end
end Review

