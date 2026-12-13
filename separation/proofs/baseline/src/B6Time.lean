import Batch2Final
import C5Full

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

open Batch2
def Dcost (n : ℕ) (s : ℝ) := log (1+n*s^2)/s^2
def duration (n : ℕ) (s : ℝ) := ⌈100000000000*Dcost n s⌉₊

theorem oneHalf {x : ℝ} (h : 1 ≤ x) : 1/2 ≤ log (1+x) := by
  have p := RangeProof.lowerLog (show 0 ≤ x by linarith)
  exact le_trans ((le_div_iff₀ (by linarith : 0<1+x)).mpr (by linarith)) p

theorem dlow (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hu : s<1) : 1/2 ≤ Dcost n s := by
  rw [Dcost,le_div_iff₀ (by positivity : 0<s^2)]
  have h : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have r := Real.log_le_log (show 0<1+s^2 by positivity) (show 1+s^2 ≤ 1+n*s^2 by
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg s)])
  exact le_trans ((le_div_iff₀ (by positivity : 0<1+s^2)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right (show s^2 ≤ 1 by nlinarith) (sq_nonneg s)]))
    ((RangeProof.lowerLog (sq_nonneg s)).trans r)

theorem time_le (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hu : s<1) :
    (duration n s:ℝ) ≤ 100000000002*Dcost n s := by
  have e := dlow n hs hu
  unfold duration
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 100000000000*Dcost n s by linarith)]

omit [NeZero n] in
theorem time_ge (n : ℕ) {s : ℝ} (hs : 0<s) :
    100000000000*log (1+n*s^2) ≤ (duration n s:ℝ)*s^2 := by
  rw [← div_le_iff₀ (by positivity : 0<s^2),mul_div_assoc]
  exact Nat.le_ceil _

theorem comparison (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hu : s<1)
    (ht : duration n s < n) :
    let T := duration n s
    1 ≤ (n:ℝ)*s^2 ∧ 1 ≤ (T:ℝ) ∧
    1+log ((n:ℝ)/T) ≤ 3*log (1+n*s^2) ∧ (T:ℝ)*s^2 ≤ 100000000002*log (1+n*s^2) := by
  let T := duration n s
  have hp := np n
  have ht' : (T:ℝ) < n := by exact_mod_cast ht
  have h : 100000000000*log (1+n*s^2) ≤ (T:ℝ)*s^2 := time_ge n hs
  have hx : 1 ≤ n*s^2 := by
    by_contra! hh
    have p := lowerLog (show 0 ≤ n*s^2 by positivity)
    have q : n*s^2/2 ≤ log (1+n*s^2) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans p
    nlinarith [mul_lt_mul_of_pos_right ht' (sq_pos_of_pos hs),show 0 < n*s^2 by positivity]
  have hl := oneHalf hx
  have ht1 : (1:ℝ) ≤ T := by
    nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ 1 by nlinarith) (Nat.cast_nonneg T)]
  have pt : 0 < (T:ℝ) := by linarith
  have b : (n:ℝ)/T ≤ 1+n*s^2 := (div_le_iff₀ pt).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ T*s^2 by linarith) hp.le])
  refine ⟨hx,ht1,by linarith [Real.log_le_log (by positivity) b],?_⟩
  have q : (T:ℝ) ≤ 100000000002*Dcost n s := time_le n hs hu
  rw [Dcost,← mul_div_assoc,le_div_iff₀ (by positivity : 0<s^2)] at q
  exact q

theorem target (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hu : s<1)
    (ht : duration n s < n) :
    let T := duration n s
    ∃ J : ℕ, 0 < J ∧ 32768*(resolution n T/T) + 2*(1/J:ℝ) ≤ s := by
  let T := duration n s
  obtain ⟨_,ht1,b,_⟩ := comparison n hs hu ht
  have pt : 0 < (T:ℝ) := by change (1:ℝ) ≤ T at ht1;linarith
  have e : (T:ℝ) ≤ n := by exact_mod_cast ht.le
  have hl := log_nonneg ((one_le_div pt).mpr e)
  have q : (65536:ℝ)^2*(1+log ((n:ℝ)/T)) ≤ T*s^2 := by
    apply le_trans _ (time_ge n hs)
    change 1+log ((n:ℝ)/T) ≤ _ at b
    linarith
  have scale : resolution n T ≤ s*T/65536 := by
    rw [resolution,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by norm_num : 0 < (65536:ℝ)^2)]
    linarith [mul_le_mul_of_nonneg_left q pt.le]
  obtain ⟨J,hJ⟩ := exists_nat_gt (4/s)
  have pj : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  have v : 1/(J:ℝ) ≤ s/4 := (div_le_iff₀ pj).mpr (by linarith [(div_lt_iff₀ hs).mp hJ])
  have r : resolution n T / T ≤ s/65536 := (div_le_iff₀ pt).mpr (by linarith)
  refine ⟨J,by exact_mod_cast pj,?_⟩
  change 32768*(resolution n T/T) + 2*(1/J:ℝ) ≤ s
  linarith

#print axioms dlow
#print axioms time_le
#print axioms time_ge
#print axioms comparison
#print axioms target
end
end Complexity

