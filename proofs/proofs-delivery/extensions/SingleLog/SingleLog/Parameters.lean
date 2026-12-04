import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The finite parameter choices in Appendix A.6.1, including ceilings and
both full-read branches. All inequalities here concern the declared resource
budget. They do not assume or assert existence of a query protocol. -/
namespace Paper01.SingleLog.Parameters

noncomputable section

def excess (s : ℝ) (T : ℕ) : ℝ := s * (T - 1 : ℝ) - 1
def windowStages (s : ℝ) : ℕ := ⌈1 / s⌉₊ + 2
def classicalStages (s γ : ℝ) : ℕ := ⌈(1 + γ) / s⌉₊ + 1
def threshold (n T : ℕ) : ℝ := 32 * (n : ℝ) * T * (2 * (n : ℝ)) ^ 3
def samples (n T : ℕ) (δ : ℝ) : ℕ := ⌈72 * T * Real.log (threshold n T) / δ ^ 2⌉₊
def compression (n T : ℕ) (δ : ℝ) : ℕ := T * (samples n T δ + 1)

theorem window_parameters {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s ≤ excess s (windowStages s) ∧ excess s (windowStages s) ≤ 2 ∧
    (windowStages s : ℝ) * s ≤ 4 ∧ 2 * windowStages s - 1 = 2 * ⌈1/s⌉₊ + 3 := by
  have h₁ := (div_le_iff₀ hs).1 (Nat.le_ceil (1/s))
  have h₂ := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 1 / s by positivity)
  have h₃ := (mul_lt_mul_of_pos_right h₂ hs)
  rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h₃
  simp only [windowStages, excess, Nat.cast_add, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, by omega⟩ <;> nlinarith only [h₁, h₃, hs1]

theorem classical_parameters {s γ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ ≤ excess s (classicalStages s γ) ∧ excess s (classicalStages s γ) ≤ 2 ∧
    (classicalStages s γ : ℝ) * s ≤ 4 ∧
    2 * classicalStages s γ - 1 = 2 * ⌈(1+γ)/s⌉₊ + 1 := by
  have h₁ := (div_le_iff₀ hs).1 (Nat.le_ceil ((1+γ)/s))
  have h₂ := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (1+γ) / s by positivity)
  have h₃ := mul_lt_mul_of_pos_right h₂ hs
  rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h₃
  simp only [classicalStages, excess, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, ?_, by omega⟩ <;> nlinarith only [h₁, h₃, hs1, hγ1]

private theorem log_small (n : ℕ) (hn : 0 < n) : 1 ≤ 2 * Real.log (2*(n:ℝ)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hall := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ 2*n)
  linarith [Real.log_two_gt_d9]

theorem compression_budget {n T : ℕ} (hn : 0 < n) (hT : 0 < T) (htn : T ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ 2) :
    (compression n T δ : ℝ) * δ^2 ≤ 592 * T^2 * Real.log (2*(n:ℝ)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have htn' : (T:ℝ) ≤ n := by exact_mod_cast htn
  have hlog := log_small n hn
  have hexp : 0 < threshold n T := by unfold threshold; positivity
  have hsmall : 1 ≤ threshold n T := by
    unfold threshold
    have hp : (1:ℝ) ≤ (2*(n:ℝ))^3 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) hT') hp
  have hbig : threshold n T ≤ (2*(n:ℝ))^8 := by
    unfold threshold
    calc
      _ ≤ 32 * (n:ℝ) * n * (2*n)^3 := by gcongr
      _ = 256 * (n:ℝ)^5 := by ring
      _ ≤ 256 * (n:ℝ)^8 := by gcongr; norm_num
      _ = _ := by ring
  have hlogB := Real.log_le_log hexp hbig
  rw [Real.log_pow] at hlogB
  have hnonneg := Real.log_nonneg hsmall
  have hceil := (Nat.ceil_lt_add_one
    (show (0:ℝ) ≤ 72 * T * Real.log (threshold n T) / δ^2 by positivity)).le
  have hk : (samples n T δ : ℝ) * δ^2 ≤ 72*T*Real.log (threshold n T) + δ^2 := by
    simpa [samples, add_mul, hδ.ne'] using mul_le_mul_of_nonneg_right hceil (sq_nonneg δ)
  have hδsq : δ^2 ≤ 4 := by nlinarith [mul_self_le_mul_self hδ.le hδ₂]
  have hTK := mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ T by positivity)
  have hlogBT := mul_le_mul_of_nonneg_left hlogB (show (0:ℝ) ≤ 72*T^2 by positivity)
  have hd := mul_le_mul_of_nonneg_left hδsq (show (0:ℝ) ≤ 2*T by positivity)
  have htl := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 8*T^2 by positivity)
  have hsqT : (T:ℝ) ≤ T^2 := by nlinarith [sq_nonneg ((T:ℝ)-1)]
  simp only [compression, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  norm_num at hlogBT
  nlinarith only [hTK, hlogBT, hd, htl, hsqT]

/-- Hard cap selected by the manuscript; the first branch reads the table. -/
def cap (n T : ℕ) (δ : ℝ) : ℕ :=
  if n ≤ T then n*n else min (n*n) (45*n*compression n T δ)

theorem cap_full_read {n T : ℕ} {δ : ℝ} (hfull : n ≤ T ∨ n ≤ compression n T δ) :
    cap n T δ = n*n := by
  unfold cap
  split
  · rfl
  · rename_i h
    obtain hd := hfull.resolve_left h
    apply min_eq_left
    calc
      n*n ≤ n*compression n T δ := Nat.mul_le_mul_left n hd
      _ ≤ 45*n*compression n T δ := Nat.mul_le_mul_right _ (by omega)

theorem cap_bound {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ 2) :
    (cap n T δ : ℝ) * δ^2 ≤ 26640 * n * T^2 * Real.log (2*(n:ℝ)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hn0 : (0:ℝ) ≤ n := by positivity
  by_cases h : n ≤ T
  · simp only [cap, if_pos h, Nat.cast_mul]
    have h' : (n:ℝ) ≤ T := by exact_mod_cast h
    have hlog := log_small n hn
    have hsqT : (T:ℝ) ≤ T^2 := by nlinarith [sq_nonneg ((T:ℝ)-1)]
    have hδsq : δ^2 ≤ 4 := by nlinarith [mul_self_le_mul_self hδ.le hδ₂]
    have hA := mul_le_mul_of_nonneg_left hδsq hn0
    have hB := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 13320*T^2 by positivity)
    have H : (n:ℝ)*δ^2 ≤ 26640*T^2*Real.log (2*(n:ℝ)) := by
      nlinarith only [hA, hB, h', hsqT, hT']
    nlinarith only [mul_le_mul_of_nonneg_left H hn0]
  · have hq : (cap n T δ : ℝ) ≤ 45*n*compression n T δ := by
      exact_mod_cast (show cap n T δ ≤ 45*n*compression n T δ from
        by simpa only [cap, if_neg h] using min_le_right (n*n) (45*n*compression n T δ))
    have hk := compression_budget hn hT (Nat.le_of_not_ge h) hδ hδ₂
    have H := mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ 45*n by positivity)
    nlinarith only [H, mul_le_mul_of_nonneg_right hq (sq_nonneg δ)]

private theorem parameter_factor {n T : ℕ} {s δ a : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hlo : a ≤ δ) (hδ : δ ≤ 2)
    (ht : (T:ℝ)*s ≤ 4) (hn : 0 < n) (hT : 0 < T) :
    (cap n T δ : ℝ) * (a^2*s^2) ≤ 426240*n*Real.log (2*(n:ℝ)) := by
  have H := cap_bound hn hT (lt_of_lt_of_le ha hlo) hδ
  have hsq := mul_self_le_mul_self ha.le hlo
  have htsq := mul_self_le_mul_self (show 0 ≤ (T:ℝ)*s by positivity) ht
  have hlog : 0 ≤ Real.log (2*(n:ℝ)) := by linarith [log_small n hn]
  have H1 : (cap n T δ : ℝ)*a^2 ≤ (cap n T δ : ℝ)*δ^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hsq]) (by positivity)
  have H2 := mul_le_mul_of_nonneg_right (H1.trans H) (sq_nonneg s)
  have H3 := mul_le_mul_of_nonneg_left htsq
    (show (0:ℝ) ≤ 26640*n*Real.log (2*(n:ℝ)) by positivity)
  nlinarith only [H2,H3]

/-- Uniform finite single-log payment for the five-batch-window choice. -/
theorem window_cap {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (cap n (windowStages s) (excess s (windowStages s)) : ℝ) ≤
      426240*n*Real.log (2*(n:ℝ)) / s^4 := by
  obtain ⟨hlo,hhi,ht,_⟩ := window_parameters hs hs1
  have H := parameter_factor hs hs hlo hhi ht hn (show 0 < windowStages s by
    unfold windowStages; omega)
  apply (le_div_iff₀ (by positivity : 0 < s^4)).mpr
  nlinarith only [H]

/-- Uniform finite single-log payment for the classical-query-scale choice. -/
theorem classical_cap {n : ℕ} (hn : 0 < n) {s γ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (cap n (classicalStages s γ) (excess s (classicalStages s γ)) : ℝ) ≤
      426240*n*Real.log (2*(n:ℝ)) / (γ^2*s^2) := by
  obtain ⟨hlo,hhi,ht,_⟩ := classical_parameters hs hs1 hγ hγ1
  exact (le_div_iff₀ (by positivity)).mpr (parameter_factor hs hγ hlo hhi ht hn (by
    unfold classicalStages; omega))

#print axioms window_cap
#print axioms classical_cap

end
end Paper01.SingleLog.Parameters
