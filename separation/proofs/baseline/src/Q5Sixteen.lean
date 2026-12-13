import B6End

namespace Review
open Real
noncomputable section
open Complexity Filter BinaryReduction.WholeWindow

/-- Simultaneous caps, including every finite dimension n ≥ 2. The same constant
works for both round bounds, and the quoted error is on the original inputs. -/
theorem theorem16 {β : ℝ} (hb : 0<β) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ, ∀ [NeZero n],2≤n → ∀ (D : InputClass) (s : ℝ),
      0<s → s ≤ (n:ℝ)^(-β) →
        ∃ R : ℕ, Exact n D s R (C*n*Dcost n s) ∧
          (R:ℝ) ≤ C*s^(-(2:ℝ)/3)*log n ∧ (R:ℝ) ≤ C/s := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (appendixA hb)
  let C : ℝ := 4*10^13+2*N
  have lb : 40000000000000 ≤ C := by
    unfold C;linarith [show 0 ≤ (N:ℝ) by positivity]
  have cp : 0<C := by linarith
  refine ⟨C,cp,?_⟩
  intro n nz hn D s hs h
  have big : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lg : 1/2 ≤ log n := by
    have y := Complexity.oneHalf (show (1:ℝ) ≤ 1 by norm_num)
    norm_num at y
    exact y.trans (log_le_log (by norm_num) big)
  have hu : s<1 := h.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
    (show (1:ℝ)<n by linarith) (by linarith))
  have dp := dlow n hs hu
  by_cases q : N≤n
  · obtain ⟨R,w,ro,r⟩ := hN n q D s hs h
    have d0 : 0 < Dcost n s := by linarith
    have lp : 0 < log n := by linarith
    have low : 25600000≤C := by linarith
    refine ⟨R,w.more ?_,ro.trans ?_,r.trans ?_⟩ <;> gcongr
  have nh : (n:ℝ) < N := by exact_mod_cast (lt_of_not_ge q)
  refine ⟨1,(everything D hs).more ?_,?_,?_⟩
  · have le : (n:ℝ) ≤ C*Dcost n s := by
      have y := mul_le_mul_of_nonneg_left dp cp.le
      unfold C at *
      linarith
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)]
  · have ye : 1 ≤ s^(-(2:ℝ)/3) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      hs hu.le (by norm_num)
    rw [Nat.cast_one]
    have a := mul_le_mul_of_nonneg_left ye cp.le
    linarith only [mul_le_mul_of_nonneg_right a (by linarith : 0≤log n),
      mul_le_mul_of_nonneg_left lg cp.le,lb]
  · rw [Nat.cast_one,le_div_iff₀ hs]
    linarith

#print axioms theorem16
end
end Review

