import FrontGridRate

/-! Inverting a uniform square-root batch budget into an exponent premium. -/
namespace Paper01.FrontInverse

open Real
noncomputable section

/-- Conditional only on the two displayed numeric bounds. The hypotheses on
precision exclude the saturation branch `max a s = s`. -/
theorem necessary {a s K R : ℝ} (hs : 0<s) (hK : 0<K) (precision : s < 1/(144*K^2))
    (lower : 1/(12*Real.sqrt (s*max a s)) ≤ R) (deadline : R ≤ K/Real.sqrt s) :
    1/(144*K^2) ≤ a := by
  let b := max a s
  have hb : 0 < b := hs.trans_le (le_max_right ..)
  have rootS : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have rootB : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have bound := lower.trans deadline
  change 1/(12*Real.sqrt (s*b)) ≤ K/Real.sqrt s at bound
  rw [Real.sqrt_mul hs.le] at bound
  have cross := (div_le_div_iff₀ (by positivity : 0 < 12 * (Real.sqrt s * Real.sqrt b)) rootS).mp bound
  have scaled : 1*Real.sqrt s ≤ (12*K*Real.sqrt b)*Real.sqrt s := by linarith only [cross]
  have d : 1 ≤ 12*K*Real.sqrt b := le_of_mul_le_mul_right scaled rootS
  have sq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) d
  have id : (12*K*Real.sqrt b)*(12*K*Real.sqrt b) = 144*K^2*b := by
    calc
      _ = (144*K^2)*(Real.sqrt b)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hb.le]
  rw [id] at sq
  have hmax : 1/(144*K^2) ≤ max a s := (div_le_iff₀ (by positivity)).mpr (by linarith only [sq])
  exact (le_max_iff.mp hmax).resolve_right precision.not_ge

/-- With the strict batch lower bound proved for the hard family, even the
threshold exponent itself is excluded. -/
theorem necessary_strict {a s K R : ℝ} (hs : 0<s) (hK : 0<K) (precision : s < 1/(144*K^2))
    (lower : 1/(12*Real.sqrt (s*max a s)) < R) (deadline : R ≤ K/Real.sqrt s) :
    1/(144*K^2) < a := by
  by_contra! failure
  have top := max_le failure precision.le
  have hb : 0 < max a s := hs.trans_le (le_max_right ..)
  have id : 1/(144*K^2) = (1/(12*K))^2 := by ring
  rw [id] at top
  have rb := Real.sqrt_le_sqrt top
  rw [Real.sqrt_sq (by positivity)] at rb
  have fact := (le_div_iff₀ (show 0<12*K by positivity)).mp rb
  have cap := lower.trans_le deadline
  rw [Real.sqrt_mul hs.le] at cap
  have cross := (div_lt_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hs)).mp cap
  nlinarith only [cross, mul_le_mul_of_nonneg_right fact (Real.sqrt_nonneg s)]

/-- The explicit upper schedule meets a prescribed batch multiplier when the
query exponent premium exceeds the corresponding squared constant ratio. -/
theorem sufficient {a s K : ℝ} (ha : 0<a) (ha1 : a≤1) (hs : 0<s) (hs1 : s≤1)
    (hK : 0<K) (premium : (774/K)^2 ≤ a) :
    (FrontGridRate.rounds a s : ℝ) ≤ K/Real.sqrt s := by
  have rad : 774/K ≤ Real.sqrt a := (Real.le_sqrt (by positivity) ha.le).mpr premium
  have factor := (div_le_iff₀ hK).mp rad
  apply (FrontGridRate.rounds_le ha ha1 hs hs1).trans
  rw [Real.sqrt_mul ha.le]
  apply (div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hs))
    (Real.sqrt_pos.mpr hs)).mpr
  calc 774 * Real.sqrt s ≤ (Real.sqrt a*K) * Real.sqrt s :=
        mul_le_mul_of_nonneg_right factor (Real.sqrt_nonneg _)
    _ = K*(Real.sqrt a*Real.sqrt s) := by ring

/-- An explicit strictly subquadratic fixed exponent for every K>774. -/
theorem choose_sufficient {K : ℝ} (hK : 774<K) :
    let a := (774/K)^2
    0 < a ∧ a < 1 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → (FrontGridRate.rounds a s : ℝ) ≤ K/Real.sqrt s := by
  dsimp only
  have hk : 0<K := by linarith
  have p : 0 < 774/K := by positivity
  have q : 774/K < 1 := (div_lt_iff₀ hk).mpr (by linarith)
  have q2 : (774/K)^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr q) (add_pos p (by norm_num : (0:ℝ)<1))]
  exact ⟨sq_pos_of_pos p, q2, fun _ hs hs1 => sufficient (sq_pos_of_pos p) q2.le hs hs1 hk le_rfl⟩

/-- For large multipliers the explicit sufficient premium lies inside the
range of the lower theorem. The same premium works at every precision. -/
theorem large_multiplier {K : ℝ} (hK : 2200 ≤ K) :
    0 < (774/K)^2 ∧ (774/K)^2 ≤ 1/8 ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → (FrontGridRate.rounds ((774/K)^2) s : ℝ) ≤ K/Real.sqrt s := by
  obtain ⟨pos,_,cost⟩ := choose_sufficient (show 774<K by linarith)
  refine ⟨pos, ?_, cost⟩
  rw [div_pow]
  apply (div_le_iff₀ (show 0 < K^2 by positivity)).mpr
  nlinarith [sq_nonneg (K-2200)]

/-- Optimal premium as an infimum. Membership in `P` means that a
dimension-independent protocol attains the requested batch multiplier at the
fixed precision. Only premiums in the hard instance theorem's range need
a lower bound; larger premiums are excluded from the lower-tail question. -/
theorem infimum_window {K s : ℝ} (hK : 2200≤K) (hs : 0<s) (fine : s<1/(144*K^2))
    (P : ℝ → Prop)
    (hard : ∀ a, 0≤a → max a s ≤ 1/8 → P a →
      ∃ R : ℝ, 1/(12*Real.sqrt (s*max a s)) < R ∧ R ≤ K/Real.sqrt s)
    (available : P ((774/K)^2)) :
    1/(144*K^2) ≤ sInf {a : ℝ | 0≤a ∧ P a} ∧
      sInf {a : ℝ | 0≤a ∧ P a} ≤ 774^2/K^2 := by
  have hk0 : 0<K := by linarith
  have low : 1/(144*K^2) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (K-2200)]
  have witness : (774/K)^2 ∈ {a : ℝ | 0≤a ∧ P a} := ⟨(large_multiplier hK).1.le, available⟩
  have lowerBound : ∀ x ∈ {a : ℝ | 0≤a ∧ P a}, 1/(144*K^2) ≤ x := by
    intro a ha
    by_cases inside : a ≤ 1/8
    · obtain ⟨R,hR,deadline⟩ := hard a ha.1 (max_le inside (fine.le.trans low)) ha.2
      exact (necessary_strict hs hk0 fine hR deadline).le
    · exact low.trans (le_of_not_ge inside)
  refine ⟨le_csInf ⟨_,witness⟩ lowerBound, ?_⟩
  simpa only [div_pow] using csInf_le ⟨_,lowerBound⟩ witness

end
end Paper01.FrontInverse
