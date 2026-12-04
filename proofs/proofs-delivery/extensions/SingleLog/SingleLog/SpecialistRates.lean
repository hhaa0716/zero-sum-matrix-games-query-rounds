import SingleLog.Parameters

/-! Rounding the learning rate and the number of microsteps in Appendix A.6.1. -/
namespace Paper01.SingleLog.SpecialistRates
open Parameters
noncomputable section

def rate (T : ℕ) (δ : ℝ) : ℝ := 1 / (⌈8 * (T : ℝ) / δ⌉₊ : ℝ)

def regret (n T : ℕ) (δ : ℝ) : ℝ :=
  Real.log (threshold n T) / (rate T δ * samples n T δ) + rate T δ * T

private theorem denominator {T : ℕ} (hT : 1 < T) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    let C : ℝ := ⌈8 * (T : ℝ) / δ⌉₊
    0 < C ∧ 8 * (T : ℝ) ≤ C * δ ∧ C * δ ≤ 9 * (T : ℝ) := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have htp : (0:ℝ) < T := by linarith
  have low := (div_le_iff₀ hδ).mp (Nat.le_ceil (8 * (T:ℝ) / δ))
  have hi := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (T:ℝ) / δ)).le hδ.le
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hi
  exact ⟨lt_of_lt_of_le (by positivity) (Nat.le_ceil _), low, by linarith⟩

theorem rate_bounds {T : ℕ} (hT : 1 < T) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    0 < rate T δ ∧ rate T δ ≤ 1/2 := by
  let C : ℝ := ⌈8 * (T:ℝ) / δ⌉₊
  obtain ⟨hC,low,_⟩ := denominator hT hδ hδ2
  change 0 < 1/C ∧ 1/C ≤ 1/2
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have C2 : 2 ≤ C := by nlinarith only [low, ht, mul_le_mul_of_nonneg_left hδ2 hC.le]
  exact ⟨one_div_pos.mpr hC, one_div_le_one_div_of_le (by norm_num) C2⟩

theorem log_threshold_pos {n T : ℕ} (hn : 0 < n) (hT : 1 < T) :
    0 < Real.log (threshold n T) := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have htr : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hc : (1:ℝ) ≤ (2*(n:ℝ))^3 := one_le_pow₀ (by linarith)
  apply Real.log_pos
  unfold threshold
  calc
    (1:ℝ) < 32 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := by gcongr

theorem samples_pos {n T : ℕ} (hn : 0 < n) (hT : 1 < T) {δ : ℝ} (hδ : 0 < δ) :
    0 < samples n T δ := by
  have ht : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlog := log_threshold_pos hn hT
  exact Nat.ceil_pos.mpr (by positivity)

theorem regret_bounds {n T : ℕ} (hn : 0 < n) (hT : 1 < T) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    0 ≤ regret n T δ ∧ regret n T δ ≤ δ/4 := by
  let C : ℝ := ⌈8 * (T:ℝ) / δ⌉₊
  let K : ℝ := samples n T δ
  let L := Real.log (threshold n T)
  obtain ⟨hC,low,hi⟩ := denominator hT hδ hδ2
  have hp : 0 < K := by
    dsimp [K]
    exact_mod_cast samples_pos hn hT hδ
  have hl : 0 < L := log_threshold_pos hn hT
  have hC' : 0 < C := hC
  have sample : 72*(T:ℝ)*L ≤ K * δ^2 :=
    (div_le_iff₀ (sq_pos_of_pos hδ)).mp (Nat.le_ceil _)
  have hcl : C*L ≤ K*δ/8 := by
    apply (mul_le_mul_iff_left₀ hδ).mp
    nlinarith only [mul_le_mul_of_nonneg_right hi hl.le, sample]
  have first : L / ((1/C)*K) ≤ δ/8 := by
    rw [show L/((1/C)*K) = C*L/K by field_simp]
    exact (div_le_iff₀ hp).mpr (by linarith only [hcl])
  have second : (1/C)*(T:ℝ) ≤ δ/8 := by
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hC').mpr (by linarith only [low])
  change 0 ≤ L / ((1/C)*K) + (1/C)*T ∧ _ ≤ _
  exact ⟨by positivity, by change L / ((1/C)*K) + (1/C)*T ≤ _; linarith⟩

#print axioms rate_bounds
#print axioms regret_bounds
end
end Paper01.SingleLog.SpecialistRates
