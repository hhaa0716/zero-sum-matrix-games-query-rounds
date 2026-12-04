import CurveRationalValueUniform
import CurveFewBatchRadius

/-! The minimax error over all bounded rational square matrices in Appendix H's
few-batch regime. The lower bound restricts a rational algorithm to binary tables;
the upper bound uses the actual value decoder on a finite compressed tape. -/
namespace Paper01.CurveRationalFewBatch
open Filter MeasureTheory Adaptive PathCollision ValueQueryModel Upper Upper.IntervalSolver
open BinaryReduction.WholeWindow
noncomputable section
universe u

private theorem trivial_value (n : ℕ) [NeZero n] {s : ℝ} (large : 1 ≤ s) :
    CurveRationalValue.Available n s 0 0 := by
  let p : Mix (Fin n) := ⟨Pi.single (0 : Fin n) 1, single_mem_stdSimplex ℝ _⟩
  let ask : Unit → Rule (Cell n) ℚ := fun _ _ _ => []
  let out : Unit → Transcript (Cell n) ℚ → Output .value n := fun _ _ =>
    midpoint (initial p p)
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,ask,out,?_⟩
  intro A hA
  have bounded (i j : Fin n) : ((A i j:ℚ):ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := allowed_bounded hA i j
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  have both := output_guarantee (sound_initial bounded p p)
    (show width (initial p p) ≤ s by simpa [width,initial] using large)
  have cost (z : Unit) : queryCount (observe ask 0 A z) ≤ 0 := by rfl
  have all : {z | Good A s .value (out z (observe ask 0 A z))} = Set.univ :=
    Set.eq_univ_of_forall (fun _ => both.2)
  refine ⟨cost,BinaryReduction.CrossOriginalModel.performance_of_pathwise _ ask 0 A 0 _ cost ?_⟩
  rw [all]
  norm_num [Measure.real]

theorem value_upper (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ), 1 ≤ b →
      (b:ℝ) ≤ Real.log n / (128 * Real.log (Real.log n)) →
      ∃ R Q : ℕ, CurveRationalValue.Available n (4100/(b:ℝ)) R Q ∧ R ≤ b ∧
        (Q:ℝ) ≤ C*n*(Real.log n)^3 := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim' := Real.tendsto_log_atTop.comp lim
  filter_upwards [CurveRationalValue.uniform,lim.eventually_gt_atTop 0,
    lim'.eventually_ge_atTop 1,lim'.eventually_ge_atTop (24600/C)] with n solve hx hy cost
  let x := Real.log (n:ℝ)
  let y := Real.log x
  change 0 < x at hx
  change 1 ≤ y at hy
  change 24600/C ≤ y at cost
  intro _ b hb cap
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  by_cases many : 4100 ≤ (b:ℝ)
  · have s1 : 4100/(b:ℝ) ≤ 1 := (div_le_one bp).mpr many
    have y0 : 0 < y := by linarith
    have cap' := (le_div_iff₀ (show 0 < 128*y by positivity)).mp cap
    have byx : (b:ℝ)*y ≤ x := by nlinarith only [cap',mul_pos bp y0]
    have bx : (b:ℝ) ≤ x := (le_mul_of_one_le_right bp.le hy).trans byx
    have sLo : 1/x ≤ 4100/(b:ℝ) := by
      calc
        1/x ≤ 1/(b:ℝ) := one_div_le_one_div_of_le bp bx
        _ ≤ 4100/(b:ℝ) := by gcongr; norm_num
    obtain ⟨R,Q,alg,hr,hq⟩ := solve _ sLo s1
    refine ⟨R,Q,alg,?_,?_⟩
    · rw [div_div_eq_mul_div] at hr
      exact_mod_cast (show (R:ℝ) ≤ b by linarith)
    · have bq : 24600*(b:ℝ)^2 ≤ C*x^2 := by
        calc
          _ ≤ C*y*(b:ℝ)^2 := by gcongr; simpa [mul_comm] using (div_le_iff₀ hC).mp cost
          _ = C*((b:ℝ)*y)*b := by ring
          _ ≤ C*x*x := by gcongr
          _ = _ := by ring
      have qle := hq.trans (min_le_right _ _)
      change (Q:ℝ) ≤ 24600*(n:ℝ)*x/(4100/(b:ℝ))^2 at qle
      change (Q:ℝ) ≤ C*(n:ℝ)*x^3
      calc
        _ ≤ 24600*(n:ℝ)*x*(b:ℝ)^2/4100^2 := by
          rw [div_pow,div_div_eq_mul_div] at qle; exact qle
        _ ≤ 24600*(n:ℝ)*x*(b:ℝ)^2 := by
          apply div_le_self (by positivity); norm_num
        _ = ((n:ℝ)*x)*(24600*(b:ℝ)^2) := by ring
        _ ≤ ((n:ℝ)*x)*(C*x^2) := by gcongr
        _ = _ := by ring
  · have s1 : 1 ≤ 4100/(b:ℝ) := (le_div_iff₀ bp).mpr (by linarith)
    refine ⟨0,0,trivial_value n s1,Nat.zero_le _,?_⟩
    rw [Nat.cast_zero]
    change (0:ℝ) ≤ C*(n:ℝ)*x^3
    positivity

/-- The absolute error is ε; the original estimation task takes a width of
2ε. Both the tape law and the single rule may depend on n and b. -/
def attainable (n b : ℕ) [NeZero n] (budget : ℝ) : Set ℝ :=
  {ε | ∃ (Ω : Type u) (m : MeasurableSpace Ω), letI := m
      ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∃ (R : ℕ) (q : ℝ), R ≤ b ∧ q ≤ budget ∧
          HasAlgorithm (n:=n) μ .rational .value (2*ε) R q}

def optimalRadius (n b : ℕ) [NeZero n] (budget : ℝ) : ℝ :=
  sInf (attainable.{u} n b budget)

/-- The upper witness also works in the universe of any competing private
tape. Transport its law, rule and decoder through a measurable equivalence. -/
private theorem lift_tape {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {n R : ℕ} [NeZero n] {D : InputClass} {t : Task} {s q : ℝ}
    (alg : HasAlgorithm (n:=n) μ D t s R q) :
    HasAlgorithm (n:=n) (μ.map (ULift.up : Ω → ULift.{u} Ω)) D t s R q := by
  obtain ⟨ask,out,ready⟩ := alg
  let e : Ω ≃ᵐ ULift.{u} Ω := MeasurableEquiv.ulift.symm
  let ask' (w : ULift.{u} Ω) := ask w.down
  let out' (w : ULift.{u} Ω) := out w.down
  refine ⟨ask',out',?_⟩
  intro A hA
  have ok := ready A hA
  let cost (w : ULift.{u} Ω) : ℝ := queryCount (observe ask' R A w)
  refine ⟨ok.mcost.comp measurable_down, (integrable_map_equiv e cost).2 ok.icost,
    (integral_map_equiv e cost).le.trans ok.cost, ok.mwin.preimage measurable_down, ?_⟩
  let wins := {w | Good A s t (out w (observe ask R A w))}
  change (2/3 : ℝ) ≤ (μ.map (ULift.up : Ω → ULift.{u} Ω)).real (ULift.down ⁻¹' wins)
  calc
    (2/3 : ℝ) ≤ μ.real (ULift.up ⁻¹' (ULift.down ⁻¹' wins : Set (ULift.{u} Ω))) := ok.win
    _ = _ := (map_measureReal_apply measurable_up (ok.mwin.preimage measurable_down)).symm

/-- For every fixed positive constant in the strict budget, these bounds
hold for all sufficiently large dimensions, simultaneously at every cap
in the stated range. The upper endpoint is itself attained. -/
theorem radius_bounds (C : ℝ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ), 1 ≤ b →
      (b:ℝ) ≤ Real.log n / (128 * Real.log (Real.log n)) →
      let budget := C*n*(Real.log n)^3
      2050/(b:ℝ) ∈ attainable.{u} n b budget ∧
      1/(4*((b:ℝ)+1)) ≤ optimalRadius.{u} n b budget ∧
      optimalRadius.{u} n b budget ≤ 2050/(b:ℝ) := by
  filter_upwards [value_upper C hC,CurveFewBatch.radius_lower.{u} C] with n up low
  intro _ b hb cap
  let budget := C*(n:ℝ)*(Real.log n)^3
  have lower : ∀ ε ∈ attainable.{u} n b budget, 1/(4*((b:ℝ)+1)) ≤ ε := by
    rintro ε ⟨Ω,m,μ,prob,R,q,hr,hq,alg⟩
    let := m
    let := prob
    obtain ⟨ask,out,ok⟩ := alg
    have bin : HasAlgorithm (n:=n) μ .binary .value (2*ε) R q :=
      ⟨ask,out,fun A hA => ok A (binary_allowed .rational hA)⟩
    exact low b hb cap ε μ q hq (CurveFewBatch.pad_batches hr bin)
  obtain ⟨R,Q,alg,hr,hq⟩ := up b hb cap
  obtain ⟨Ω,m,μ,prob,val⟩ := alg
  let := m
  let := prob
  have cert : 2050/(b:ℝ) ∈ attainable.{u} n b budget := by
    refine ⟨ULift.{u} Ω,inferInstance,μ.map ULift.up,inferInstance,R,(Q:ℝ),hr,hq,?_⟩
    rw [show 2*(2050/(b:ℝ)) = 4100/(b:ℝ) by ring]
    exact lift_tape μ val.hasAlgorithm
  exact ⟨cert, le_csInf ⟨_,cert⟩ lower, csInf_le ⟨_,lower⟩ cert⟩

theorem radius_order (C : ℝ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ), 1 ≤ b →
      (b:ℝ) ≤ Real.log n / (128 * Real.log (Real.log n)) →
      let budget := C*n*(Real.log n)^3
      1/(8*(b:ℝ)) ≤ optimalRadius.{u} n b budget ∧
      optimalRadius.{u} n b budget ≤ 2050/(b:ℝ) := by
  filter_upwards [radius_bounds.{u} C hC] with n bounds
  intro _ b hb cap
  obtain ⟨_,lo,hi⟩ := bounds b hb cap
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  exact ⟨(one_div_le_one_div_of_le (by positivity) (by linarith)).trans lo,hi⟩

#print axioms value_upper
#print axioms radius_bounds
#print axioms radius_order
end
end Paper01.CurveRationalFewBatch
