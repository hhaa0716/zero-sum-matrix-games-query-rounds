import LasVegasEntries

/-! Dimension- and precision-independent constants for the zero-error algorithm.
The verifier's two empirical supports, its rounding cost, and the expected full
fallback are absorbed using the same logarithm as the public query bound. -/
namespace Paper01.Upper.ZeroPublicScale
open GroupedParameters LasVegasActual
noncomputable section

def queryFactor (a : ℝ) : ℝ :=
  28 * (2 : ℝ) ^ (7/2 : ℝ) * GroupedUniformRates.queryFactor a + 140

def batchFactor (a : ℝ) : ℝ :=
  Real.sqrt 2 * GroupedUniformRates.batchFactor a + 2

theorem queryFactor_pos (a : ℝ) : 0 < queryFactor a := by
  have h : (0 : ℝ) < GroupedUniformRates.queryFactor a :=
    zero_lt_one.trans_le (le_max_left _ _)
  unfold queryFactor
  positivity

theorem batchFactor_pos {a : ℝ} (ha : 0 < a) : 0 < batchFactor a := by
  have h := GroupedUniformRates.batch_factor_pos ha
  unfold batchFactor
  positivity

private theorem log_bounds {n : ℕ} {s : ℝ} (hn : 0 < n) (hs : 0 < s) (hs1 : s < 1) :
    1 ≤ 2 * Real.log (2*(n:ℝ)/s) ∧
    Real.log (2*(n:ℝ)) ≤ Real.log (2*(n:ℝ)/s) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ 2*n := by linarith
  have step : 2*(n:ℝ) ≤ 2*n/s := (le_div_iff₀ hs).2
    (mul_le_of_le_one_right (by positivity) hs1.le)
  have h := Real.log_le_log (by norm_num) (hn2.trans step)
  exact ⟨by linarith [Real.log_two_gt_d9], Real.log_le_log (by positivity) step⟩

private theorem half_scale {n : ℕ} {a s : ℝ} (hn : 0 < n) (hs : 0 < s) (hs1 : s < 1) :
    GroupedUniformRates.scale n a (s/2) ≤
      (4 * (2:ℝ)^(7/2:ℝ)) * GroupedUniformRates.scale n a s := by
  let L := Real.log (2*(n:ℝ)/s)
  have hL := (log_bounds hn hs hs1).1
  change 1 ≤ 2*L at hL
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have two : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
    ((le_div_iff₀ hs).2 (by linarith))
  have hl : Real.log (2*(n:ℝ)/(s/2)) = Real.log 2 + L := by
    rw [show 2*(n:ℝ)/(s/2) = 2 * (2*n/s) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hl0 : 0 ≤ Real.log 2 + L := by linarith [Real.log_two_gt_d9]
  have sq : (Real.log 2 + L)^2 ≤ (2*L)^2 := by
    exact pow_le_pow_left₀ hl0 (by linarith) _
  have hp : (s/2)^(-(7/2:ℝ)) = s^(-(7/2:ℝ))*(2:ℝ)^(7/2:ℝ) := by
    rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    simp [div_eq_mul_inv]
  unfold GroupedUniformRates.scale
  rw [hl,hp]
  change _ ≤ _ * ((n:ℝ)^(1+a)*s^(-(7/2:ℝ))*L^2)
  calc
    _ ≤ (n:ℝ)^(1+a)*(s^(-(7/2:ℝ))*(2:ℝ)^(7/2:ℝ))*(2*L)^2 :=
      mul_le_mul_of_nonneg_left sq (by positivity)
    _ = _ := by ring

theorem verification_entries {n : ℕ} {a s : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hs : 0 < s) (hs1 : s < 1) :
    2*(n:ℝ)*verifierCount n s + 1 ≤ 140 * GroupedUniformRates.scale n a s := by
  let L := Real.log (2*(n:ℝ)/s)
  let Z := (n:ℝ)^(1+a) * s^(-(7/2:ℝ))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hL, hl⟩ := log_bounds hn hs hs1
  change 1 ≤ 2*L at hL
  change Real.log (2*(n:ℝ)) ≤ L at hl
  have hL0 : 0 ≤ L := by linarith
  have hlog : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hc := (Nat.ceil_lt_add_one
    (show 0 ≤ 32*Real.log (2*(n:ℝ))/s^2 by positivity)).le
  change (verifierCount n s : ℝ) ≤ _ at hc
  have hc' : (verifierCount n s : ℝ) ≤ 32*L/s^2+1 :=
    hc.trans (by gcongr)
  have np : (n:ℝ) ≤ (n:ℝ)^(1+a) := by
    calc (n:ℝ) = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have sp : 1 ≤ s^(-(7/2:ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hs hs1.le
      (by norm_num : -(7/2:ℝ) ≤ 0)
  have sp2 : 1/s^2 ≤ s^(-(7/2:ℝ)) := by
    simpa [Real.rpow_neg hs.le, Real.rpow_two, one_div] using
      Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num : -(7/2:ℝ) ≤ -2)
  have nZ : (n:ℝ) ≤ Z := by
    simpa [Z] using mul_le_mul np sp zero_le_one (by positivity)
  have nZ2 : (n:ℝ)/s^2 ≤ Z := by
    simpa [Z,div_eq_mul_inv] using mul_le_mul np sp2 (by positivity) (by positivity)
  have oneZ := hn1.trans nZ
  have Z0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hLsq : L ≤ 2*L^2 := by nlinarith only [mul_le_mul_of_nonneg_left hL hL0]
  have hone : 1 ≤ 4*L^2 := by
    nlinarith only [show 1 ≤ (2*L)^2 from one_le_pow₀ hL]
  change _ ≤ 140*(Z*L^2)
  calc
    2*(n:ℝ)*verifierCount n s + 1 ≤ 2*n*(32*L/s^2+1)+1 := by gcongr
    _ = 64*((n:ℝ)/s^2)*L+2*n+1 := by ring
    _ ≤ 64*Z*L+3*Z := by nlinarith only [mul_le_mul_of_nonneg_right nZ2 hL0, nZ, oneZ]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hLsq Z0,
      mul_le_mul_of_nonneg_left hone Z0]

theorem entries {n : ℕ} {a s : ℝ} (hn : 0 < n) (ha : 0 < a) (hs : 0 < s) (hs1 : s < 1) :
    7 * (DenseSchedule.queryCoefficient (H a) (κ a) * (n:ℝ)^(1+a) *
      (s/2)^(-(7/2:ℝ)) * (Real.log (2*(n:ℝ)/(s/2)))^2) +
      2*(n:ℝ)*verifierCount n s + 1 ≤ queryFactor a * GroupedUniformRates.scale n a s := by
  let Q := GroupedUniformRates.queryFactor a
  have hQ : 0 ≤ Q := (zero_le_one.trans (le_max_left _ _))
  have cmp : DenseSchedule.queryCoefficient (H a) (κ a) ≤ Q := le_max_right _ _
  have sc : 0 ≤ GroupedUniformRates.scale n a (s/2) := by
    unfold GroupedUniformRates.scale
    positivity
  have candidate := mul_le_mul_of_nonneg_right cmp sc
  have half := mul_le_mul_of_nonneg_left (half_scale (a:=a) hn hs hs1) hQ
  have verify := verification_entries hn ha hs hs1
  change _ ≤ (28*(2:ℝ)^(7/2:ℝ)*Q+140)*GroupedUniformRates.scale n a s
  have eq : DenseSchedule.queryCoefficient (H a) (κ a) * (n:ℝ)^(1+a) *
      (s/2)^(-(7/2:ℝ))*(Real.log (2*(n:ℝ)/(s/2)))^2 =
      DenseSchedule.queryCoefficient (H a) (κ a) * GroupedUniformRates.scale n a (s/2) := by
    unfold GroupedUniformRates.scale
    ring
  rw [eq]
  linarith only [candidate, half, verify]

theorem batches (a : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    GroupedUniformRates.batchFactor a / Real.sqrt (s/2) + 2 ≤ batchFactor a / Real.sqrt s := by
  have hsqrt := Real.sqrt_pos.2 hs
  have hone : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs1.le
  rw [Real.sqrt_div hs.le, div_div_eq_mul_div, div_add' _ _ _ hsqrt.ne']
  apply div_le_div_of_nonneg_right _ hsqrt.le
  unfold batchFactor
  nlinarith only [hone]

theorem expected_entries {n : ℕ} [NeZero n] (hn : 1 < n) (A : DenseStage.Matrix n)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (a s : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hs : 0 < s) (hs1 : s < 1) :
    LasVegasEntries.expectedEntries A a s hs ≤ queryFactor a * GroupedUniformRates.scale n a s :=
  (LasVegasEntries.expected_entries_bound hn A hA a s ha ha1 hs hs1).trans
    (entries (by omega) ha hs hs1)

theorem singleton_entries {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hs1 : s < 1) :
    1 ≤ queryFactor a * GroupedUniformRates.scale 1 a s := by
  have h := verification_entries (n:=1) (by decide) ha hs hs1
  have hQ : 140 ≤ queryFactor a := by
    have pos : 0 < GroupedUniformRates.queryFactor a := zero_lt_one.trans_le (le_max_left _ _)
    unfold queryFactor
    exact le_add_of_nonneg_left (by positivity)
  have sc : 0 ≤ GroupedUniformRates.scale 1 a s := by
    unfold GroupedUniformRates.scale
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right hQ sc)
  exact (le_add_of_nonneg_left (by positivity : 0 ≤ 2*((1:ℕ):ℝ)*(verifierCount 1 s : ℝ))).trans h

theorem singleton_batches {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hs1 : s < 1) :
    1 ≤ batchFactor a / Real.sqrt s := by
  have hb := GroupedUniformRates.batch_factor_pos ha
  have hh : 0 ≤ GroupedUniformRates.batchFactor a / Real.sqrt (s/2) := by positivity
  exact (by linarith : 1 ≤ GroupedUniformRates.batchFactor a / Real.sqrt (s/2) + 2).trans
    (batches a hs hs1)

#print axioms entries
#print axioms expected_entries
#print axioms batches
#print axioms singleton_entries
#print axioms singleton_batches
end
end Paper01.Upper.ZeroPublicScale
