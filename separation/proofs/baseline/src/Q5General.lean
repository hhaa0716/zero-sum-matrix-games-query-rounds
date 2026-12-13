import Q5Fit
import Q5Budget

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Filter
variable {δ ρ : ℝ}

theorem inv_log : Tendsto (fun n : ℕ => exp (-log n)) atTop (nhds 0) := by
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp l)

theorem cap_eq {n : ℕ} (h : 0<log n) :
    shrink (horizon n) = 1/(log n)^8 := by
  rw [shrink,horizon,show -2*(4*log (log n)) = -(↑(8:ℕ)*log (log n)) by norm_num;ring,
    exp_neg,exp_nat_mul,exp_log h,one_div]

theorem general (hd : 0<δ) (hd1 : δ<1) (hr : 0<ρ) :
    ∃ (T R : ℕ) (C : ℝ), 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ J, 0<J →
      ∀ (g : ℝ) (k : ℕ), 1≤g → RoundBudget.star n < RoundBudget.star g + k →
      ∀ rows cols : Finset (Fin n), horizon n*(prescribed rows cols).card ≤ 8*n*g →
        Can (T*(R+k)) (C*n*g) ρ
          (fun (x : Grid n J) a => Hybrid δ rows cols (realGame (board x)) a) := by
  let d := δ/5
  have dp : 0<d := by unfold d;positivity
  have d1 : d<1 := by unfold d;linarith
  obtain ⟨T,t⟩ := exists_nat_gt (2/d)
  have tp : 0 < (T:ℝ) := lt_trans (by positivity) t
  have t0 := Nat.cast_pos.mp tp
  have big := ((div_lt_iff₀ dp).mp t).le
  let e := ρ/(1+T*3)
  have ep : 0<e := by unfold e;positivity
  have cost : e + T*(3*e) = ρ := by unfold e;field_simp
  obtain ⟨B,hB,db,eb⟩ := large_start dp ep
  obtain ⟨r,C,hC,oracle⟩ := oracle_size dp d1 ep
  have cp : 0<C := by linarith
  have bp : 0<B := by linarith
  have rp := rate_pos d
  refine ⟨T,r+3,T*(3*C+(2*B+12)*rate d),by positivity,?_⟩
  have lg : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lg2 : Tendsto (fun n : ℕ => log (log n)) atTop atTop := Real.tendsto_log_atTop.comp lg
  filter_upwards [slots_lim.eventually oracle,logs_fit,lg.eventually (eventually_ge_atTop 8),
    lg.eventually (eventually_ge_atTop C),lg.eventually (eventually_ge_atTop (T:ℝ)),
    lg2.eventually (eventually_ge_atTop B),inv_log.eventually (gt_mem_nhds ep)]
      with n machine fit hx c ht hl hi
  intro nz J hJ g k hg hk rows cols hdsg
  have x4 : 4 ≤ log n := by linarith
  have xp : 0 < log n := by linarith
  have x1 : 1≤log n := by linarith
  have xn : log n ≤ (n:ℝ) := (le_self_pow₀ x1 (by decide : 16≠0)).trans fit
  have llo : B ≤ horizon n := by unfold horizon;linarith
  have lhi : horizon n ≤ n := by
    apply le_trans _ ((pow_le_pow_right₀ x1 (by decide : 2≤16)).trans fit)
    unfold horizon
    nlinarith [log_le_sub_one_of_pos xp]
  have sg : g ≤ B*g := le_mul_of_one_le_left (by linarith) hB
  have sb : B ≤ B*g := le_mul_of_one_le_right bp.le hg
  have steps : RoundBudget.star (horizon n) < RoundBudget.star (B*g) + k :=
    lt_of_le_of_lt (RoundBudget.star_mono lhi)
      (lt_of_lt_of_le hk (Nat.add_le_add_right (RoundBudget.star_mono sg) _))
  obtain ⟨M,hM,mm,om⟩ := machine n J hJ
  obtain ⟨sn,sm⟩ := slots_upper x4 fit
  have sp : (0:ℝ) < slots n := lt_of_lt_of_le (div_pos (xp.trans_le xn) xp) (Nat.le_ceil _)
  have mp := (Nat.cast_pos (α:=ℝ)).mpr hM
  have lgm : 0 ≤ log (slots n) := nonneg_of_mul_nonneg_right (mp.le.trans mm) cp
  have size := mm.trans (mul_le_mul_of_nonneg_left (log_le_log sp (Nat.cast_le.mpr sn)) cp.le)
  have hit := (seed_exponent hx c size).trans hi.le
  obtain ⟨h1,h2,h3⟩ := small_exceptions x4 fit ht
  have space : (startCount n:ℝ) + T*(4*n*shrink (horizon n)) ≤ slots n := by
    rw [cap_eq xp]
    exact room x4 fit ht
  have y := shrink_anti sb
  have v := shrink_anti llo
  have sol := assemble dp (hB.trans sb) (hB.trans llo) hM hJ (by positivity : 0<(log n)^6)
    h1 h2 (by linarith) (by linarith) (by linarith [shrink_pos B]) om steps rows cols
    t0 big h3 (by positivity) space hit
  rw [show 5*d=δ by unfold d;ring,cost] at sol
  apply sol.mono _ le_rfl (fun _ _ => id)
  rw [mul_assoc (T:ℝ) _ (n:ℝ),mul_assoc (T:ℝ)]
  apply mul_le_mul_of_nonneg_left _ tp.le
  apply stage_bound hg hB hC (size.trans (mul_le_mul_of_nonneg_left xn cp.le)) _ _ hdsg
  linarith only [mul_le_mul_of_nonneg_left sm cp.le]

#print axioms general
end
end Review

