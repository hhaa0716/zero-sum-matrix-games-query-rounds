import Q5Size

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Filter
variable {T : ℕ} {x C : ℝ}

theorem room (hx : 4 ≤ x) (hn : x^16 ≤ (n:ℝ)) (ht : (T:ℝ) ≤ x) :
    (⌈(n:ℝ)/x^2⌉₊:ℝ) + T*(4*n*(1/x^8)) ≤ (⌈(n:ℝ)/x⌉₊:ℝ) := by
  have p : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  have lo : x^2 ≤ (n:ℝ) := (pow_le_pow_right₀ one (by decide : 2≤16)).trans hn
  apply le_trans _ (Nat.le_ceil _)
  apply le_trans (add_le_add (ceiling_near ((one_le_div (by positivity)).mpr lo))
    (mul_le_mul_of_nonneg_right ht (by positivity)))
  have z : 4 ≤ x^5 := hx.trans (le_self_pow₀ one (by decide))
  have zz : x*(4*n*(1/x^8)) ≤ (n:ℝ)/x^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg n)]
  apply le_trans (add_le_add le_rfl zz)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n),show 0 ≤ (n:ℝ) by positivity]

theorem slots_upper (hx : 4 ≤ log n) (hn : (log n)^16 ≤ (n:ℝ)) :
    slots n ≤ n ∧ (slots n:ℝ)*log (slots n) ≤ 2*n := by
  have p : 0 < log n := by linarith
  have lo : log n ≤ (n:ℝ) := (le_self_pow₀ (by linarith : 1≤log n)
    (by decide : 16 ≠ 0)).trans hn
  have y : (slots n:ℝ) ≤ 2*((n:ℝ)/log n) := ceiling_near ((one_le_div p).mpr lo)
  rw [←mul_div_assoc,le_div_iff₀ p] at y
  have le : (slots n:ℝ) ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (slots n))]
  have pos : 0 < (slots n:ℝ) :=
    lt_of_lt_of_le (div_pos (p.trans_le lo) p) (Nat.le_ceil _)
  exact ⟨by exact_mod_cast le, (mul_le_mul_of_nonneg_left (Real.log_le_log pos le)
    pos.le).trans y⟩

theorem seed_exponent [NeZero n] (hx : 8 ≤ log n) (c : C ≤ log n)
    (hM : (M:ℝ) ≤ C*log n) :
    exp ((M:ℝ)*(2*log n)-startCount n*((log n)^6/(2*n))) ≤ exp (-log n) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have p : 0 < log n := by linarith
  have m : (M:ℝ) ≤ (log n)^2 :=
    hM.trans ((mul_le_mul_of_nonneg_right c p.le).trans_eq (sq _).symm)
  have k : (n:ℝ)/(log n)^2 ≤ startCount n := Nat.le_ceil _
  have y := mul_le_mul_of_nonneg_right k (show 0 ≤ (log n)^6/(2*n) by positivity)
  rw [show (n:ℝ)/(log n)^2*((log n)^6/(2*n)) = (log n)^4/2 by field_simp] at y
  apply exp_monotone
  linarith only [y,mul_le_mul_of_nonneg_right m p.le,
    mul_le_mul_of_nonneg_right hx (show 0 ≤ (log n)^3 by positivity),
    le_self_pow₀ (by linarith : 1 ≤ log n) (by decide : 3≠0),p]

theorem small_exceptions (hx : 4 ≤ log n) (hn : (log n)^16 ≤ (n:ℝ)) (ht : (T:ℝ) ≤ log n) :
    (log n)^6 ≤ n*shrink (horizon n) ∧ (log n)^6*shrink (horizon n)<1 ∧
    T*(log n)^6 ≤ (n:ℝ)^(0.8:ℝ) := by
  have p : 0<log n := by linarith
  have one : 1≤log n := by linarith
  have eq : shrink (horizon n) = 1/(log n)^8 := by
    rw [shrink,horizon,show -2*(4*log (log n)) = -(↑(8:ℕ)*log (log n)) by norm_num;ring,
      exp_neg,exp_nat_mul,exp_log p,one_div]
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),←pow_add]
    exact (pow_le_pow_right₀ one (by decide : 6+8 ≤ 16)).trans hn
  · rw [←mul_div_assoc,mul_one,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by linarith) (by decide)
  have np : (1:ℝ) ≤ n := (one_le_pow₀ one).trans hn
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  apply le_trans _ (rpow_le_rpow_of_exponent_le np (by norm_num : (1:ℝ)/2≤0.8))
  have y := rpow_le_rpow (show 0 ≤ (log n)^16 by positivity) hn (by norm_num : (0:ℝ) ≤ 1/2)
  rw [←Real.rpow_natCast_mul p.le,show (↑(16:ℕ):ℝ)*(1/2)=8 by norm_num,
    show (8:ℝ)=↑(8:ℕ) by norm_num,Real.rpow_natCast] at y
  rw [←pow_succ']
  exact (pow_le_pow_right₀ one (by decide : 6+1≤8)).trans y

#print axioms room
#print axioms slots_upper
#print axioms seed_exponent
#print axioms small_exceptions
end
end Review

