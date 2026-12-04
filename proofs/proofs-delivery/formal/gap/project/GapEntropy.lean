import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! Entropy centers on compact convex feasible faces, including boundary minimizers. -/
noncomputable section
open scoped Topology BigOperators
open Set Filter Finset

namespace Paper01.GapEntropy
variable {ι : Type*} [Fintype ι]

def entropy (p : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i)

def mix (p q : ι → ℝ) (a : ℝ) : ι → ℝ :=
  fun i => (1-a)*p i+a*q i

def kl (q p : ι → ℝ) : ℝ := ∑ i, q i * Real.log (q i / p i)

lemma continuous_entropy : Continuous (entropy (ι := ι)) := by
  unfold entropy
  fun_prop

theorem center_exists {K : Set (ι → ℝ)} (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ p ∈ K, ∀ q ∈ K, entropy p ≤ entropy q := by
  obtain ⟨p, hp, h⟩ := hc.exists_isMinOn hn continuous_entropy.continuousOn
  exact ⟨p, hp, fun q hq => h hq⟩

omit [Fintype ι] in
lemma mix_mem {K : Set (ι → ℝ)} (hK : Convex ℝ K) {p q : ι → ℝ}
    (hp : p ∈ K) (hq : q ∈ K) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    mix p q a ∈ K :=
  hK hp hq (sub_nonneg.mpr ha.2) ha.1 (by ring)

/-- A vanishing coordinate can occur only if every feasible vector vanishes there. -/
theorem center_support {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hpos : ∀ p ∈ K, ∀ i, 0 ≤ p i) {p q : ι → ℝ} (hp : p ∈ K) (hq : q ∈ K)
    (hmin : ∀ z ∈ K, entropy p ≤ entropy z) {j : ι} (hj : p j = 0) :
    q j = 0 := by
  classical
  by_contra hn
  have hqj : 0 < q j := lt_of_le_of_ne (hpos q hq j) (Ne.symm hn)
  let u := -( |entropy q - entropy p| + 1) / q j
  let a := Real.exp u
  have hu : u < 0 := div_neg_of_neg_of_pos (by linarith [abs_nonneg (entropy q - entropy p)]) hqj
  have ha : 0 < a := Real.exp_pos u
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr hu.le
  have hadj : Real.log a * q j = -( |entropy q - entropy p| + 1) := by
    change Real.log (Real.exp u) * q j = _
    rw [Real.log_exp]
    exact div_mul_cancel₀ _ hqj.ne'
  have hs (i : ι) :
      mix p q a i * Real.log (mix p q a i) ≤
        (1-a)*(p i*Real.log (p i)) + a*(q i*Real.log (q i)) +
          if i=j then a*(Real.log a*q j) else 0 := by
    by_cases hij : i = j
    · subst i
      simp only [mix, hj, mul_zero, zero_add, if_true, Real.log_mul ha.ne' hqj.ne']
      ring_nf
      exact le_rfl
    · rw [if_neg hij, add_zero]
      exact Real.convexOn_mul_log.2 (hpos p hp i) (hpos q hq i)
        (sub_nonneg.mpr ha1) ha.le (by ring)
  have hs' := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => hs i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, hadj] at hs'
  change entropy (mix p q a) ≤ (1-a)*entropy p+a*entropy q+a*(-(|entropy q-entropy p|+1)) at hs'
  have hlow := hmin _ (mix_mem hK hp hq ⟨ha.le, ha1⟩)
  have hsign : entropy q - entropy p - (|entropy q-entropy p| + 1) < 0 := by
    linarith [le_abs_self (entropy q - entropy p)]
  nlinarith [mul_neg_of_pos_of_neg ha hsign]

omit [Fintype ι] in
private lemma deriv_coordinate {p q : ι → ℝ} (i : ι) (h : p i = 0 → q i = 0) :
    HasDerivAt (fun a => mix p q a i * Real.log (mix p q a i))
      ((Real.log (p i)+1)*(q i-p i)) 0 := by
  by_cases hp : p i = 0
  · simp only [mix, hp, h hp, mul_zero, add_zero, zero_mul, sub_self]
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · have hl : HasDerivAt (fun a => mix p q a i) (q i-p i) 0 := by
      have h := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0)).mul_const (p i)).add
        ((hasDerivAt_id (0:ℝ)).mul_const (q i))
      convert h using 1 <;> first | rfl | ring
    have hbase : mix p q 0 i = p i := by simp [mix]
    simpa only [Function.comp_def, hbase] using
      (Real.hasDerivAt_mul_log (hbase ▸ hp : mix p q 0 i ≠ 0)).comp 0 hl

theorem center_projection {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hpos : ∀ p ∈ K, ∀ i, 0 ≤ p i) {p q : ι → ℝ} (hp : p ∈ K) (hq : q ∈ K)
    (hmin : ∀ z ∈ K, entropy p ≤ entropy z)
    (hm : ∑ i, q i = ∑ i, p i) :
    kl q p ≤ entropy q - entropy p := by
  have hs (i : ι) : p i = 0 → q i = 0 := center_support hK hpos hp hq hmin
  have hd : HasDerivAt (fun a => entropy (mix p q a))
      (∑ i, (Real.log (p i)+1)*(q i-p i)) 0 :=
    HasDerivAt.fun_sum fun i _ => deriv_coordinate i (hs i)
  have hn : 0 ≤ ∑ i, (Real.log (p i)+1)*(q i-p i) := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with a ha ha1
    have hv := hmin _ (mix_mem hK hp hq ⟨le_of_lt (Set.mem_Ioi.mp ha), (Set.mem_Iio.mp ha1).le⟩)
    have hzero : mix p q 0 = p := by ext; simp [mix]
    simpa [hzero] using mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp ha).le) (sub_nonneg.mpr hv)
  have hid (i : ι) : (Real.log (p i)+1)*(q i-p i) =
      (q i*Real.log (q i)-p i*Real.log (p i)) -
      q i*Real.log (q i/p i) + (q i-p i) := by
    by_cases hp0 : p i = 0
    · simp [hp0, hs i hp0]
    by_cases hq0 : q i = 0
    · simp [hq0]; ring
    rw [Real.log_div hq0 hp0]
    ring
  simp only [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, hm,
    sub_self, add_zero] at hn
  change 0 ≤ entropy q - entropy p - kl q p at hn
  linarith

theorem nested_sum (K : ℕ → Set (ι → ℝ)) (p : ℕ → ι → ℝ)
    (hconv : ∀ t, Convex ℝ (K t)) (hpos : ∀ t z, z ∈ K t → ∀ i, 0 ≤ z i)
    (hp : ∀ t, p t ∈ K t) (hnest : ∀ t, K (t+1) ⊆ K t)
    (hmin : ∀ t z, z ∈ K t → entropy (p t) ≤ entropy z)
    (hm : ∀ t, ∑ i, p t i = 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, kl (p (t+1)) (p t) ≤ entropy (p T) - entropy (p 0) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have h := center_projection (hconv T) (hpos T) (hp T) (hnest T (hp (T+1)))
      (hmin T) ((hm (T+1)).trans (hm T).symm)
    linarith

end Paper01.GapEntropy
