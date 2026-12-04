import CurveAllTaskLower
import CurveContinuousParameters

/-! The inverse-logarithmic-accuracy lower bound is uniform in the budget.
Here f is the logarithm of the query-to-dimension ratio. The same n threshold
works on the entire interval, for either board class and each of the three tasks. -/
namespace Paper01.CurveContinuousLower
open Filter MeasureTheory BinaryReduction.WholeWindow
universe u

theorem middle :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (f : ℝ),
      4*Real.log (Real.log n) ≤ f → f ≤ Real.log n/10 →
      ∀ (R : ℕ) (D : InputClass) (t : Task)
        {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ℝ), q ≤ n * Real.exp f →
        HasAlgorithm (n:=n) μ D t (1/Real.log n) R q →
        Real.log n/(32*Real.sqrt f) < R := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim DiagonalGateParameters.eventual_hypotheses,
    lim.eventually_ge_atTop (1024:ℝ),eventually_ge_atTop (1:ℕ)] with n hx large hn
  let x := Real.log (n:ℝ)
  change 1 ≤ Real.log x ∧ 16*Real.log x ≤ x at hx
  change 1024 ≤ x at large
  have xp : 0 < x := by linarith
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  intro _ f low high R board task Ω _ μ _ q cheap run
  by_contra! deadline
  obtain ⟨h,L,hh,hL,dsize,len,clock⟩ :=
    CurveContinuousParameters.gates x f hx.1 low high
  let d := 2*h*(h*L+1)
  have dp : 0 < d := by dsimp [d]; positivity
  have dr : (d:ℝ) = 2*(h:ℝ)*((h:ℝ)*L+1) := by simp [d]
  have dx : (d:ℝ) < x := by rw [dr]; linarith only [dsize,xp]
  have len' : 10*(L:ℝ)*Real.log x ≤ x := by
    nlinarith only [len,mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α:=ℝ) L),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (show 0 ≤ Real.log x by linarith [hx.1])]
  obtain ⟨m,_,fit,fills,radix⟩ := DiagonalInterpolate.bracket (by omega : 0<n) dp hL
    (x:=x) rfl (by linarith) dx.le len'
  have x4 : 4 ≤ x := by linarith
  have expm := CurveContinuousParameters.alphabet (x:=x) (f:=f) rfl
    (by omega : 0<n) x4 hx.2 dx.le len fills
  have x2 : x^2 ≤ Real.exp f := calc
    _ = Real.exp (2*Real.log x) := by
      rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log xp]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [low,hx.1])
  have exp1 : 1 ≤ Real.exp f := (Real.one_le_exp_iff).2 (by linarith only [low,hx.1])
  have efm : Real.exp f ≤ (m:ℝ) :=
    (Real.exp_le_exp.mpr (show f ≤ 2*f by linarith only [low,hx.1])).trans expm
  have mge : 2*x ≤ (m:ℝ) := by
    nlinarith only [efm,x2,mul_nonneg xp.le (show 0 ≤ x-2 by linarith)]
  have m24 : 24 ≤ m := by exact_mod_cast (show (24:ℝ) ≤ m by linarith)
  have fit' : ((h*L+1)*m^L)*(2*h) ≤ n := by
    simpa [d, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using fit
  have sep : 1/x < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) := by
    apply one_div_lt_one_div_of_lt _ (dr ▸ dx)
    rw [←dr]
    exact_mod_cast dp
  have rounds : R ≤ h*L := by exact_mod_cast deadline.trans clock
  have cost := CurveAllTaskLower.binary_block n h L m R hh hL m24 rounds fit' (1/x) sep
    (CurveAllTaskLower.tail_small hh hL x4 dsize mge) board task μ q run
  have dim' : (n:ℝ) ≤ 3*x*(m:ℝ)^L :=
    fills.trans (by gcongr)
  have forc : (n:ℝ)*(m:ℝ) ≤ 864*x*q := calc
    _ ≤ (3*x*(m:ℝ)^L)*m := mul_le_mul_of_nonneg_right dim' (by positivity)
    _ = 864*x*((m:ℝ)^L*m/288) := by ring
    _ ≤ _ := by gcongr
  have ef : 864*x < Real.exp f := lt_of_lt_of_le
    (by nlinarith only [mul_pos xp (show 0 < x-864 by linarith)] : 864*x < x^2) x2
  have mlarge : 864*x*Real.exp f < m := calc
    _ < Real.exp f * Real.exp f := mul_lt_mul_of_pos_right ef (Real.exp_pos _)
    _ = Real.exp (2*f) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := expm
  have cc := mul_le_mul_of_nonneg_left cheap (show 0 ≤ 864*x by positivity)
  have mm := mul_lt_mul_of_pos_left mlarge npos
  nlinarith only [forc,cc,mm]

#print axioms middle
end Paper01.CurveContinuousLower
