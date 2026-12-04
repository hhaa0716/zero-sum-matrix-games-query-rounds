import Mathlib

/-! An adaptive finite-branching rejection phase. The state may store the
whole history. After either stopping condition the caller marks every
remaining test as a virtual hit. -/
namespace Paper01.GapEndPhase

open Finset
noncomputable section
variable {S I : Type*} [Fintype I]

/-- Total mass of paths having fewer than m hits at the horizon. -/
def short (wt : S → I → ℝ) (next : S → I → S) (hit : S → I → Bool)
    (m : ℕ) : ℕ → S → ℕ → ℝ
  | 0, _, k => if k < m then 1 else 0
  | b+1, s, k => ∑ i, wt s i * short wt next hit m b (next s i) (k+if hit s i then 1 else 0)

private theorem one_step (wt : I → ℝ) (hit : I → Bool) {p : ℝ}
    (hsum : ∑ i, wt i = 1) (hp : p ≤ ∑ i, if hit i then wt i else 0)
    (hn : ∀ i, 0 ≤ wt i) :
    (∑ i, wt i * (if hit i then Real.exp (-1) else 1)) ≤ 1-p/2 := by
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num : 0 < (2:ℝ))
    linarith [Real.add_one_le_exp (1:ℝ)]
  have calc' : (∑ i, wt i * (if hit i then Real.exp (-1) else 1)) ≤
      ∑ i, (wt i - (if hit i then wt i else 0) / 2) := by
    apply sum_le_sum
    intro i _
    cases hit i <;> simp only [Bool.false_eq_true, if_false, if_true, mul_one,
      zero_div, sub_zero, le_refl]
    nlinarith only [mul_le_mul_of_nonneg_left hhalf (hn i)]
  rw [sum_sub_distrib, ← sum_div, hsum] at calc'
  linarith

theorem short_bound (wt : S → I → ℝ) (next : S → I → S)
    (hit : S → I → Bool) (m : ℕ) {p : ℝ}
    (hn : ∀ s i, 0 ≤ wt s i) (hsum : ∀ s, ∑ i, wt s i = 1)
    (hcap : ∀ s, p ≤ ∑ i, if hit s i then wt s i else 0)
    (hp₁ : p ≤ 1) (b : ℕ) (s : S) (k : ℕ) :
    short wt next hit m b s k ≤ Real.exp ((m:ℝ)-k) * (1-p/2)^b := by
  induction b generalizing s k with
  | zero =>
    simp only [short, pow_zero, mul_one]
    split_ifs with h
    · exact Real.one_le_exp (sub_nonneg.mpr (by exact_mod_cast h.le))
    · exact (Real.exp_pos _).le
  | succ b ih =>
    have hfac : 0 ≤ Real.exp ((m:ℝ)-k)*(1-p/2)^b :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    calc
      short wt next hit m (b+1) s k ≤
          ∑ i, wt s i * (Real.exp ((m:ℝ)-(k+if hit s i then 1 else 0 : ℕ)) *
            (1-p/2)^b) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ _) (hn _ _)
      _ = (∑ i, wt s i*(if hit s i then Real.exp (-1) else 1)) *
          (Real.exp ((m:ℝ)-k)*(1-p/2)^b) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        cases hit s i
        · simp
        · simp only [if_true, Nat.cast_add, Nat.cast_one]
          rw [show (m:ℝ)-((k:ℝ)+1) = ((m:ℝ)-k)+(-1) by ring, Real.exp_add]
          ring
      _ ≤ (1-p/2)*(Real.exp ((m:ℝ)-k)*(1-p/2)^b) :=
        mul_le_mul_of_nonneg_right (one_step _ _ (hsum s) (hcap s) (hn s)) hfac
      _ = _ := by ring

/-- For B >= 4Fm the probability of exhausting B proposals without m
virtual hits is at most exp(-m), even for a state-dependent transition law. -/
theorem exhaustion (wt : S → I → ℝ) (next : S → I → S)
    (hit : S → I → Bool) (m B : ℕ) {F : ℝ} (hF : 1 ≤ F)
    (hn : ∀ s i, 0 ≤ wt s i) (hsum : ∀ s, ∑ i, wt s i = 1)
    (hcap : ∀ s, 1/F ≤ ∑ i, if hit s i then wt s i else 0)
    (hlen : 4*F*m ≤ B) (s : S) :
    short wt next hit m B s 0 ≤ Real.exp (-(m:ℝ)) := by
  have hFpos : 0 < F := by linarith
  have h1 : 1/F ≤ 1 := (div_le_one hFpos).2 hF
  have h0 : 0 ≤ 1-(1/F)/2 := by linarith
  have hle : 1-(1/F)/2 ≤ Real.exp (-(1/F)/2) := by
    linarith [Real.add_one_le_exp (-(1/F)/2)]
  have hpower := pow_le_pow_left₀ h0 hle B
  have hs := short_bound wt next hit m hn hsum hcap h1 B s 0
  simp only [Nat.cast_zero, sub_zero] at hs
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left hpower (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  field_simp [ne_of_gt hFpos]
  nlinarith only [hlen]

end
end Paper01.GapEndPhase
