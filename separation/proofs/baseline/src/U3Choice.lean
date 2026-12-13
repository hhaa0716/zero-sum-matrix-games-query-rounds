import U3Span

namespace Thin
open Real Filter
noncomputable section
variable {n M : ℕ} {s p : ℝ}

theorem coverage (hm : 4096 ≤ (M:ℝ)) (hs : 0<s) (hs' : s<1)
    (mm : 1048576*log n ≤ M*s^2) (mn : (M:ℝ) ≤ n) :
    ∃ (p : ℝ) (L : ℕ), 0<p ∧ p≤1 ∧ 1≤p*M ∧ 1≤p*(s*M/32) ∧
      n*p ≤ (L:ℝ) ∧ (L:ℝ) ≤ 2*n*p ∧ p*M*s^2 = 1048576*log M := by
  have pos : 0 < (M:ℝ) := by linarith
  have lo : 1/2 ≤ log M := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [log_inv,← one_div] at h
    have hi : 1/(M:ℝ) ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
    linarith
  let p := 1048576*log M/(M*s^2)
  have lp : 0 < log M := by linarith
  have hp : 0 < p := by unfold p;positivity
  have pu : p ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
    linarith only [mm,Real.log_le_log pos mn])
  have eq : p*M*s^2 = 1048576*log M := by unfold p;field_simp
  have need : 32 ≤ p*M*s := by
    have e : p*M*s^2 ≤ p*M*s :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have pm : 1 ≤ p*M := by
    linarith [mul_le_of_le_one_right (show 0 ≤ p*M by positivity) hs'.le]
  have np : 1 ≤ n*p := by linarith [mul_le_mul_of_nonneg_left mn hp.le]
  let L := ⌈n*p⌉₊
  have lower : n*p ≤ (L:ℝ) := Nat.le_ceil _
  have high : (L:ℝ) < n*p+1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨p,L,hp,pu,pm,by linarith,lower,by linarith,eq⟩

theorem expWeight (hn : 0 < (n:ℝ)) (hm : 4096 ≤ (M:ℝ))
    (mm : 1048576*log n ≤ M*s^2) (mn : (M:ℝ) ≤ n) :
    (n:ℝ)*M^2 ≤ exp ((s/512)*(s*M/32-2*(s/512)*M)) := by
  have mp : 0 < (M:ℝ) := by linarith
  rw [← Real.log_le_log_iff (show 0 < (n:ℝ)*M^2 by positivity) (exp_pos _),log_exp,
    log_mul hn.ne' (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [log_le_log mp mn,mm,log_nonneg (show 1 ≤ (n:ℝ) by linarith)]

theorem expError (hm : 4096 ≤ (M:ℝ)) (hp : 0<p)
    (eq : p*M*s^2 = 1048576*log M) :
    (M:ℝ)^8 * exp (4*(p*s/512)^2/p*M) ≤ exp ((p*s/512)*(s*M/32)) := by
  have mp : 0 < (M:ℝ) := by linarith
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_mul (by positivity)
    (exp_pos _).ne',log_pow,Nat.cast_ofNat,log_exp]
  have id : 4*(p*s/512)^2/p*M = p*M*s^2/65536 := by field_simp;ring
  linarith only [eq,id,log_nonneg (show 1 ≤ (M:ℝ) by linarith)]

theorem chosen (hn : 0 < (n:ℝ)) (hl : (10:ℝ)^12 ≤ log n) (hs : 0 < s) (hs' : s < 1)
    (h : (n:ℝ)^(-(1:ℝ)/100) ≤ s) :
    ∃ (M : ℕ) (P : Param n M s), 4096*n*P.p*M ≤ (8589934592:ℝ) * RangeProof.F n s := by
  obtain ⟨M,hm,lg,mm,size,mn,le⟩ := planSpan hn hl hs hs' h
  obtain ⟨p,L,hp,pu,pm,can,lo,hi,eq⟩ := coverage hm hs hs' mm mn
  have hu : p*s/512 ≤ p/4 := by nlinarith
  have goal : 4*(6*(s*M/32)+4) ≤ s*M := by
    have e : (M:ℝ)*s^2 ≤ M*s := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  let P : Param n M s := ⟨p,s/512,p*s/512,s*M/32,L,hp,pu,pm,by positivity,by linarith,
    by positivity,hu,by positivity,can,lo,hi,hm,lg,size,
    expWeight hn hm mm mn,expError hm hp eq,goal⟩
  refine ⟨M,P,?_⟩
  change 4096*n*p*M ≤ 8589934592 * ((n:ℝ)/s^2 * log (1+RangeProof.D n s))
  field_simp
  linarith only [le,eq,mul_le_mul_of_nonneg_left le hn.le,
    congrArg (fun t => t*(n:ℝ)) eq]

theorem choice_large : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0<s → s<1 →
    (n:ℝ)^(-(1:ℝ)/100) ≤ s →
    ∃ (M : ℕ) (P : Param n M s), 4096*n*P.p*M ≤ (10:ℝ)^30 * RangeProof.F n s := by
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop ((10:ℝ)^12)),
    eventually_ge_atTop (1:ℕ)] with n hlog hn
  intro s hs hs' h
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨M,P,b⟩ := chosen pos hlog hs hs' h
  have nn : 0 ≤ RangeProof.F n s := by
    have a : 0 ≤ RangeProof.D n s := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  exact ⟨M,P,b.trans (mul_le_mul_of_nonneg_right (by norm_num) nn)⟩
#print axioms chosen
#print axioms choice_large
end
end Thin