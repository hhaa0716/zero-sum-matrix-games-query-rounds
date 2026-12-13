import W4Span
namespace Thin
open Real Filter
noncomputable section
variable {n M : ℕ} {s G : ℝ}

theorem blockLength (P : Param n M s) (hs : 0<s) (hs' : s<1)
    (hl : (10:ℝ)^12 ≤ log n) (hη : P.η=s/512)
    (hM : (M:ℝ) ≤ 2097152*(log n/s^2)) :
    ∃ B : ℕ, 0<B ∧ exp (2*P.η*B) ≤ exp (log n/256) ∧
      (3:ℝ)*⌈(M:ℝ)/B⌉₊ ≤ (10:ℝ)^10/s := by
  have lp : 0 < log n := by linarith
  let B := ⌈log n/(4*s)⌉₊
  have lo : log n/(4*s) ≤ (B:ℝ) := Nat.le_ceil _
  have hi : (B:ℝ) < log n/(4*s)+1 := Nat.ceil_lt_add_one (by positivity)
  have bp : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity) lo
  rw [div_le_iff₀ (by positivity)] at lo
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at hi
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hM
  refine ⟨B,by exact_mod_cast bp,?_,?_⟩
  · rw [hη,exp_le_exp]
    linarith
  have e : (M:ℝ)/B ≤ 8388608/s := by
    rw [div_le_div_iff₀ bp hs]
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith
  have r := Nat.ceil_lt_add_one (show 0 ≤ (M:ℝ)/B by positivity)
  rw [le_div_iff₀ hs]
  rw [le_div_iff₀ hs] at e
  linarith only [e,mul_lt_mul_of_pos_left r hs,hs']

theorem blockFits (hn : 0 < (n:ℝ)) (hl : (10:ℝ)^12 ≤ log n)
    (hm : (M:ℝ) ≤ exp (log n/32)) (hg : G ≤ exp (log n/256)) (gp : 0<G)
    {K : ℕ} (hk : (K:ℝ)+1 ≤ 130*(M:ℝ)^3*G^4) :
    ((M:ℝ)*(K+1))^2 ≤ n := by
  have le : (M:ℝ)*(K+1) ≤ 130*(M:ℝ)^4*G^4 :=
    (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg M)).trans_eq (by ring)
  apply (pow_le_pow_left₀ (by positivity) le 2).trans
  calc
    _ = 16900*(M:ℝ)^8*G^8 := by ring
    _ ≤ exp (log n/2)*exp (log n/32)^8*exp (log n/256)^8 := by
      have a : 16900 ≤ exp (log n/2) := by linarith [Real.add_one_le_exp (log n/2)]
      gcongr
    _ ≤ n := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
      apply le_trans _ (exp_log hn).le
      rw [exp_le_exp]
      push_cast
      linarith

theorem candidates (hn : 0 < (n:ℝ)) (hl : (10:ℝ)^12 ≤ log n) (m1 : 1≤(M:ℝ))
    (hm : (M:ℝ) ≤ exp (log n/32)) (g1 : 1≤G) (hg : G ≤ exp (log n/256)) :
    ∃ (K : ℕ) (δ : ℝ), 0<δ ∧ δ≤1 ∧ δ*(2*M*G^2)^2 ≤ 1 ∧
      (1-δ)^K ≤ 1/(32*M) ∧ ((M:ℝ)*(K+1))^2 ≤ n := by
  have mp : 0 < (M:ℝ) := by linarith
  have gp : 0<G := by linarith
  let δ := 1/(2*M*G^2)^2
  let K := ⌈128*(M:ℝ)^3*G^4⌉₊
  have dp : 0<δ := by unfold δ;positivity
  have low : δ*(2*M*G^2)^2 = 1 := by unfold δ;field_simp
  have du : δ≤1 := by
    have e : 1 ≤ 2*M*G^2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ g1)
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ e)
  have kl : 128*(M:ℝ)^3*G^4 ≤ K := Nat.le_ceil _
  have kh : (K:ℝ) < 128*(M:ℝ)^3*G^4+1 := Nat.ceil_lt_add_one (by positivity)
  have ek : 32*M ≤ δ*K := by
    apply le_trans _ (mul_le_mul_of_nonneg_left kl dp.le)
    exact le_of_eq (by unfold δ;field_simp;ring)
  have ku : (K:ℝ)+1 ≤ 130*(M:ℝ)^3*G^4 := by
    have h := one_le_mul_of_one_le_of_one_le (show 1 ≤ (M:ℝ)^3 from one_le_pow₀ m1) (show 1 ≤ G^4 from one_le_pow₀ g1)
    linarith
  refine ⟨K,δ,dp,du,low.le,?_,blockFits hn hl hm hg gp ku⟩
  have h : 1-δ ≤ exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr du) h K).trans
  rw [← exp_nat_mul,mul_neg,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [Real.add_one_le_exp ((K:ℝ)*δ)])
#print axioms blockLength
#print axioms candidates
end
end Thin