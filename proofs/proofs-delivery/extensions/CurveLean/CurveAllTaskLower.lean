import DiagonalBinaryLower
import CurveAllTaskParameters

/-! Quantitative binary witnesses for all three tasks at dimension-dependent
precision. A substantial mass on an unrevealed terminal row forces search. -/
namespace Paper01.CurveAllTaskLower
open Filter MeasureTheory BinaryReduction.WholeWindow
universe u

private theorem clean {q Z : ℝ} (big : 24 ≤ Z)
    (hit : (1/12 : ℝ) ≤ (⌈12*q⌉₊ : ℝ) * (1/Z)) : Z/288 ≤ q := by
  have pos : 0<Z := by linarith
  rw [← div_eq_mul_one_div] at hit
  have lower := (le_div_iff₀ pos).mp hit
  have hq : 0 ≤ 12*q := by
    by_contra! hn
    rw [Nat.ceil_eq_zero.mpr hn.le, Nat.cast_zero] at lower
    linarith
  linarith [Nat.ceil_lt_add_one hq]

theorem binary_block (n h L m R : ℕ) [NeZero n]
    (hh : 0<h) (hL : 0<L) (hm : 24 ≤ m) (hr : R ≤ h*L)
    (fit : ((h*L+1)*m^L)*(2*h) ≤ n)
    (s : ℝ) (hs : s < 1/(2*(h:ℝ)*((h:ℝ)*L+1)))
    (tail : 1/((m:ℝ)^L*FrontSearchCore.mass h L s) ≤ 1/2)
    (D : InputClass) (t : Task) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ)
    (run : HasAlgorithm (n:=n) μ D t s R q) : (m:ℝ)^L*m/288 ≤ q := by
  let size := FrontBitSpec.size h L m
  let : NeZero size := ⟨(FrontBitSpec.size_pos hh (by omega : 0 < m)).ne'⟩
  obtain ⟨ask,out,correct⟩ := run
  have onlyBits : HasAlgorithm (n:=n) μ .binary t s R q :=
    ⟨ask,out,fun A a => correct A (binary_allowed D a)⟩
  have reduced := FrontPadNative.restrict (n:=size) fit onlyBits
  obtain ⟨W,fw,nw,A,bounded,sep,coupled,search⟩ :=
    FrontBitWitness.hard h L m R hh hL (by omega) hr s hs
  let := fw
  let := nw
  have hm' : (24:ℝ) ≤ m := by exact_mod_cast hm
  have one : 1 ≤ (m:ℝ)^L := one_le_pow₀ (by linarith)
  apply clean (Z:=(m:ℝ)^L*m) (by nlinarith only [hm',mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α:=ℝ) m)])
  by_cases taskGap : t = .gap
  · subst t
    have need := FrontBitTransfer.required_search (n:=size) (A true) R s _ _
      (bounded true) search μ q reduced
    linarith only [need,tail]
  · have bears : t=.value ∨ t=.both := by cases t <;> simp_all
    exact FrontBitTransfer.required (n:=size) A R s _ bounded
      (fun w => by linarith only [hs,sep w]) coupled μ t bears q reduced

/-- If the binary separation is at least twice the requested accuracy, the
probability of guessing a sufficient terminal mass is small uniformly. -/
theorem tail_small {h L m : ℕ} (hh : 0<h) (hL : 0<L) {x : ℝ}
    (hx : 4 ≤ x) (dx : 2*(h:ℝ)*((h:ℝ)*L+1) ≤ x/2) (radix : 2*x ≤ m) :
    1 / ((m:ℝ)^L * FrontSearchCore.mass h L (1/x)) ≤ 1/2 := by
  have x0 : 0 < x := by linarith
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  let k : ℝ := (h:ℝ)*L+1
  have k0 : 0 < k := by dsimp [k]; positivity
  change 2*(h:ℝ)*k ≤ x/2 at dx
  have help : k ≤ (h:ℝ)*k := le_mul_of_one_le_left k0.le h1
  have dm : 1/x ≤ FrontSearchCore.mass h L (1/x) := by
    change 1/x ≤ 1/k - 2*(h:ℝ)*(1/x)
    field_simp [x0.ne',k0.ne']
    nlinarith only [dx,help,k0]
  have m1 : (1:ℝ) ≤ m := by linarith
  have powb : (m:ℝ) ≤ (m:ℝ)^L := by
    simpa only [pow_one] using (pow_le_pow_right₀ m1 (show 1 ≤ L by omega))
  have product : 2 ≤ (m:ℝ)^L * FrontSearchCore.mass h L (1/x) := by
    calc
      2 = (2*x)*(1/x) := by field_simp
      _ ≤ _ := mul_le_mul (radix.trans powb) dm (by positivity)
        (pow_nonneg (Nat.cast_nonneg _) _)
  exact (div_le_div_iff₀ (by linarith : 0 < (m:ℝ)^L * FrontSearchCore.mass h L (1/x))
    (by norm_num : (0:ℝ)<2)).mpr (by linarith only [product])

theorem every_dimension :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ),
      (R:ℝ) ≤ Real.log n/(64*Real.sqrt (Real.log (Real.log n))) →
      ∀ (D : InputClass) (t : Task) {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ),
        HasAlgorithm (n:=n) μ D t (1/Real.log n) R q →
        (n:ℝ)*(Real.log n)^8/1728 ≤ q := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim DiagonalGateParameters.eventual_hypotheses,
    lim.eventually_ge_atTop (4:ℝ), eventually_ge_atTop (1:ℕ)] with n good hx hn
  intro _ R deadline D t Ω _ μ _ q run
  let x := Real.log (n:ℝ)
  change 1 ≤ Real.log x ∧ 16*Real.log x ≤ x at good
  change 4 ≤ x at hx
  obtain ⟨h,L,hh,hL,gap,length,clock⟩ := CurveAllTaskParameters.choose x good.1 good.2
  let d := 2*h*(h*L+1)
  have hdp : 0 < d := by dsimp [d]; positivity
  have dr : (d:ℝ) = 2*(h:ℝ)*((h:ℝ)*L+1) := by simp [d]
  have dx : (d:ℝ) < x := by rw [dr]; linarith only [gap,hx]
  have len : 10*(L:ℝ)*Real.log x ≤ x := by
    have z := (le_div_iff₀ (show 0<16*Real.log x by linarith [good.1])).mp length
    nlinarith only [z, mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (show 0 ≤ Real.log x by linarith [good.1])]
  obtain ⟨m,_,fit,expand,radix⟩ :=
    DiagonalInterpolate.bracket (by omega : 0<n) hdp hL rfl hx dx.le len
  have hm : 24 ≤ m := by
    have h9 : (4:ℝ)^9 ≤ x^9 := by gcongr
    norm_num at h9
    exact_mod_cast (show (24:ℝ) ≤ m by linarith)
  have radix' : 2*x ≤ (m:ℝ) := by
    have h8 : (4:ℝ)^8 ≤ x^8 := by gcongr
    norm_num at h8
    have step : (4:ℝ) * x ≤ x^8*x := mul_le_mul_of_nonneg_right (by linarith only [h8]) (by linarith only [hx])
    rw [←pow_succ] at step
    change (4:ℝ)*x ≤ x^9 at step
    change x^9/2 ≤ (m:ℝ) at radix
    linarith only [step,radix]
  have fit' : ((h*L+1)*m^L)*(2*h) ≤ n := by
    simpa [d, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using fit
  have hs : 1/x < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) := by
    apply one_div_lt_one_div_of_lt _ (dr ▸ dx)
    rw [←dr]
    exact_mod_cast hdp
  have raw := binary_block n h L m R hh hL hm (by exact_mod_cast deadline.trans clock)
    fit' (1/x) hs (tail_small hh hL hx gap radix') D t μ q run
  exact DiagonalBudgetArithmetic.normalize dx.le expand radix raw

theorem budget_lower (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ) (D : InputClass) (t : Task)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), q ≤ C*n*(Real.log n)^7 →
      HasAlgorithm (n:=n) μ D t (1/Real.log n) R q →
      Real.log n/(64*Real.sqrt (Real.log (Real.log n))) < R := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [every_dimension.{u}, lim.eventually_gt_atTop (1728*C),
    lim.eventually_gt_atTop (0:ℝ)] with n low hx pos
  intro _ R D t Ω _ μ _ q cheap run
  by_contra! time
  have paid := low R time D t μ q run
  have npos := NeZero.pos n
  have positive : 0 < (n:ℝ)*(Real.log n)^7 := by positivity
  have strict := mul_lt_mul_of_pos_left (show 1728*C < Real.log n from hx) positive
  nlinarith only [paid,cheap,strict]

#print axioms binary_block
#print axioms every_dimension
#print axioms budget_lower
end Paper01.CurveAllTaskLower
