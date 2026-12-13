import B6Caps
import Batch2Closed

/-! All-accuracy joint guarantee via the batching proof with B = K = 1.
The constants are uniform over every dimension, including the small cases. -/
namespace Complexity
open Real BinaryReduction.WholeWindow
noncomputable section
variable {n T : ℕ} {s : ℝ}

theorem log_sq_control {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : y ≤ x)
    (large : 100*log x ≤ y) : (log x)^2 ≤ y * (1+log (x/y)) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have hn := log_nonneg hx
  have hl := log_nonneg ((one_le_div yp).mpr h)
  by_cases e : (log x)^2 ≤ y
  · exact e.trans (le_mul_of_one_le_right yp.le (by linarith))
  have lx : 100 < log x := by
    by_contra! le
    exact e (by nlinarith)
  have lp : 0 < log x := by linarith
  have mid := Real.log_le_sub_one_of_pos (div_pos lp (by norm_num : (0:ℝ)<8))
  rw [Real.log_div lp.ne' (by norm_num)] at mid
  have ll := Real.log_le_log yp (le_of_not_ge e)
  rw [Real.log_pow] at ll
  push_cast at ll
  have lim : log y ≤ log x / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  rw [Real.log_div xp.ne' yp.ne']
  nlinarith [mul_le_mul_of_nonneg_right large hn,mul_le_mul_of_nonneg_left lim yp.le]

theorem log_low (n : ℕ) [NeZero n] (hs : 0 < s) (hu : s < 1) :
    log n ≤ Dcost n s := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have d : 0 < s^2 := by positivity
  have h := RangeProof.upperLog (x:=n*s^2) (b:=1/s^2) (by positivity)
    ((one_le_div d).mpr (by nlinarith))
  rw [show 1/s^2 * (n * s^2) = n by field_simp,div_mul_eq_mul_div,one_mul] at h
  exact (Real.log_le_log p (show (n:ℝ) ≤ 1+n by linarith)).trans h

theorem singleton_params (n : ℕ) [NeZero n] (hs : 0 < s) (hu : s < 1)
    (ht : duration n s < n) :
    let T := duration n s
    Batch2.Parameters n T 1 1 (Batch2.resolution n T) := by
  let T := duration n s
  have h : 100000000000 * Dcost n s ≤ (T:ℝ) := Nat.le_ceil _
  have le : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
  have ln := Real.log_nonneg le
  have l : 100 * log n ≤ (T:ℝ) := by linarith [log_low n hs hu]
  have e : (T:ℝ) ≤ n := by exact_mod_cast ht.le
  have big : 3 ≤ (T:ℝ) := by linarith [dlow n hs hu]
  have tp : 0 < (T:ℝ) := by linarith
  have lg := Real.log_nonneg ((one_le_div tp).mpr e)
  have u : 0 < (T:ℝ) * (1+log ((n:ℝ)/T)) :=
    mul_pos tp (by linarith)
  refine ⟨by exact_mod_cast tp,ht.le,by decide,by decide,Real.sqrt_pos.mpr u,le_rfl,?_,?_,?_⟩
  · rw [Batch2.resolution,Real.sq_sqrt u.le]
    simpa only [Nat.cast_one,one_mul] using log_sq_control le (show 1 ≤ (T:ℝ) by linarith) e l
  · simpa only [Nat.cast_one,mul_one] using big
  · change 20*((1:ℕ):ℝ)^2*log n ≤ ((1:ℕ):ℝ)*T
    push_cast
    linarith

/-- For every positive dimension and real accuracy in (0,1) the very
same tape answers both tasks, with hard caps and measure at least 3/4. -/
theorem critical (n : ℕ) [NeZero n] (D : InputClass) (hs : 0 < s) (hu : s < 1) :
    ∃ R : ℕ, (R:ℝ) ≤ 6400000000128 * Dcost n s ∧
      Exact n D s R (19200000000384 * n * Dcost n s) := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have duration_up := time_le n hs hu
  have d := dlow n hs hu
  by_cases ht : duration n s < n
  · have h := singleton_params n hs hu ht
    let T := duration n s
    let : NeZero (duration n s) := ⟨h.t.ne'⟩
    obtain ⟨J,hJ,a⟩ := target n hs hu ht
    have game := transfer D h hJ a (Batch2.exists_simulator h hJ)
    have cap : Batch2.cap T 1 = 32*T := by simp [Batch2.cap]
    refine ⟨2*Batch2.cap T 1,?_,game.more ?_⟩
    · rw [cap]
      push_cast
      unfold T
      linarith
    · apply (Nat.cast_le.mpr (min_le_right ..)).trans
      change (↑(6*n*1*Batch2.cap T 1) : ℝ) ≤ _
      rw [cap]
      push_cast
      unfold T
      linarith [mul_le_mul_of_nonneg_left duration_up p.le]
  · refine ⟨1,by push_cast;linarith,(everything D hs).more ?_⟩
    have lower : (n:ℝ) ≤ duration n s := by exact_mod_cast le_of_not_gt ht
    have l : (n:ℝ) ≤ 19200000000384 * Dcost n s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left l p.le]

#print axioms log_sq_control
#print axioms singleton_params
#print axioms critical
end
end Complexity

