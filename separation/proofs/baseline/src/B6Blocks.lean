import B6Time

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

open Batch2
variable {T : ℕ} {z : ℝ}
omit [NeZero n] in
theorem blockChoice {t l r : ℝ} (hl : 1 ≤ l) (hr : 0<r) (hr1 : r≤1)
    (h : r*l ≤ 1) (ht : 50000000000 ≤ t*r^3) :
    ∃ B : ℕ, 0<B ∧ (B:ℝ)*l ≤ t*r/100000 ∧ 3*(B:ℝ) ≤ t ∧ t*r ≤ 200000*B*l := by
  have p : 0<l := by linarith
  have a : 0<t := pos_of_mul_pos_left (by linarith : 0 < t*r^3) (by positivity)
  have u : 2 ≤ t*r/(100000*l) := by
    rw [le_div_iff₀ (by positivity : 0<100000*l)]
    apply le_of_mul_le_mul_right _ (show 0<r^2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h hr.le]
  let B := ⌊t*r/(100000*l)⌋₊
  have e : t*r/(100000*l) < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have b : (B:ℝ) ≤ t*r/(100000*l) := Nat.floor_le (by positivity)
  have pos : 0 < (B:ℝ) := by linarith
  have q := (le_div_iff₀ (by positivity : 0<100000*l)).mp b
  refine ⟨B,by exact_mod_cast pos,by linarith,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl pos.le,mul_le_mul_of_nonneg_left hr1 a.le]
  · nlinarith [(div_lt_iff₀ (by positivity : 0<100000*l)).mp e,
      mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) ≤ B) p.le]

theorem params (n : ℕ) [NeZero n] {s r : ℝ} (hs : 0<s) (hu : s<1)
    (ht : duration n s < n) (hl : 1 ≤ log n) (hr : 0<r) (hr1 : r≤1)
    (h : r*log n ≤ 1) (e : r^3 = s^2) :
    let T := duration n s
    ∃ B K : ℕ, Parameters n T B K (resolution n T) ∧
      (T:ℝ)*r ≤ 200000*B*log n := by
  let T := duration n s
  obtain ⟨x,t1,_,u⟩ := comparison n hs hu ht
  change (1:ℝ) ≤ T at t1
  change (T:ℝ)*s^2 ≤ _ at u
  have a := oneHalf x
  have pt : (0:ℝ)<T := by linarith
  have lp : 0<log n := by linarith
  have t : 50000000000 ≤ (T:ℝ)*r^3 := by
    rw [e];exact le_trans (by linarith) (time_ge n hs)
  obtain ⟨B,hb,b,z,v⟩ := blockChoice hl hr hr1 h t
  have pb : (0:ℝ)<B := by exact_mod_cast hb
  let L := 1+log ((n:ℝ)/T)
  have l : 1 ≤ L := le_add_of_nonneg_right (log_nonneg ((one_le_div pt).mpr
    (by exact_mod_cast ht.le)))
  have ub : (T:ℝ)*s^2 ≤ 100000000002*100*L := by
    have p : log (1+n*s^2) ≤ 100*L := by
      by_cases big : log (1+n*s^2) ≤ 20
      · linarith
      · have tn : 1+n*s^2 ≤ 2*(n/T)*(T*s^2) := by
          rw [show 2*((n:ℝ)/T)*(T*s^2) = 2*(n*s^2) by field_simp]
          linarith
        have q := log_le_log (by positivity) tn
        have r1 : 0 < (n:ℝ)/T := div_pos (np n) pt
        rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) r1.ne'] at q
        have hlog : log ((T:ℝ)*s^2) ≤ 1/2*log (1+n*s^2)+40 := by
          let y := log (1+n*s^2)
          have xy : 1≤y := by unfold y;linarith
          have e1 := log_le_log (show 0 < T*s^2 by positivity) u
          rw [log_mul (by norm_num : (100000000002:ℝ) ≠ 0) (by linarith)] at e1
          have e2 := log_le_sub_one_of_pos (show 0 < y/2 by linarith)
          rw [log_div (by linarith) (by norm_num)] at e2
          have e3 := log_le_log (by norm_num : (0:ℝ)<100000000002)
            (by norm_num : (100000000002:ℝ) ≤ 2^37)
          rw [log_pow] at e3
          push_cast at e3
          unfold y at e2
          linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
        unfold L at *
        linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  let K := ⌈20*(B:ℝ)^2*log n/T⌉₊
  have klo : 20*(B:ℝ)^2*log n/T ≤ K := Nat.le_ceil _
  have kp : (0:ℝ)<K := lt_of_lt_of_le (by positivity) klo
  have khi : (K:ℝ) ≤ 20*(B:ℝ)^2*log n/T + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have c : (B:ℝ)*K*(log n)^2 ≤ (T:ℝ)*L := by
    have c1 := pow_le_pow_left₀ (by positivity) b 3
    rw [div_pow,mul_pow (T:ℝ),e] at c1
    have c2 := (le_div_iff₀ (by norm_num : (0:ℝ)<100000^3)).mp c1
    have c3 : (B:ℝ)*(log n)^2 ≤ T/100000 := by
      nlinarith only [mul_le_mul_of_nonneg_right b lp.le,mul_le_mul_of_nonneg_left h pt.le]
    have j := (mul_le_mul_of_nonneg_right khi (show 0 ≤ (B:ℝ)*(log n)^2 by positivity))
    apply le_of_mul_le_mul_right _ pt
    have bound := mul_le_mul_of_nonneg_right j pt.le
    rw [show (20*(B:ℝ)^2*log n/T + 1)*(B*(log n)^2)*T =
      20*(B*log n)^3+(B*(log n)^2)*T by field_simp] at bound
    linarith only [bound,c2,mul_le_mul_of_nonneg_right ub (sq_nonneg (T:ℝ)),
      mul_le_mul_of_nonneg_right c3 pt.le,mul_le_mul_of_nonneg_left l (sq_nonneg (T:ℝ)),
      sq_nonneg (T:ℝ)]
  have p : 0 < (T:ℝ)*L := mul_pos pt (by linarith)
  exact ⟨B,K,⟨by exact_mod_cast pt,ht.le,hb,by exact_mod_cast kp,
    sqrt_pos.mpr p,le_rfl,c.trans_eq (Real.sq_sqrt p.le).symm,z,
    (div_le_iff₀ pt).mp klo⟩,v⟩

#print axioms blockChoice
#print axioms params
end
end Complexity

