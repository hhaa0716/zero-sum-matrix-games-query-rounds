import FareyHardEndToEnd
import FrontCoarsePay

/-! Uniform worst-case batch lower bound in the full bounded-denominator
range. For large public caps a hard pair with a smaller denominator cap
belongs to the same promised class. For the remaining caps the constant
zero and one boards already require a first observation. -/

namespace Paper01.FareyClassLower
open Filter MeasureTheory Adaptive ValueQueryModel NearSimulation
open BinaryReduction.WholeWindow GapRationalReadout
universe u

private theorem weaken {D E : ℕ} (hle : D ≤ E) {v : ℝ} :
    BoundedFraction D v → BoundedFraction E v := by
  rintro ⟨a,b,hb,bd,eq⟩
  exact ⟨a,b,hb,bd.trans hle,eq⟩

private theorem shrink {D : ℕ} {x y : ℝ} (hy : 0 < y) (hs : (D:ℝ)^2 ≤ x/y) :
    ((D/3:ℕ):ℝ)^2 ≤ x/(8*y) := by
  have hnat : 3*(D/3) ≤ D := by omega
  have hr : (3:ℝ)*((D/3:ℕ):ℝ) ≤ (D:ℝ) := by exact_mod_cast hnat
  have sqr := mul_self_le_mul_self (by positivity) hr
  have h8 : 8*((D/3:ℕ):ℝ)^2 ≤ (D:ℝ)^2 := by
    nlinarith only [sqr,sq_nonneg ((D/3:ℕ):ℝ)]
  apply (le_div_iff₀ (by positivity : 0 < 8*y)).mpr
  calc
    _ = (8*((D/3:ℕ):ℝ)^2)*y := by ring
    _ ≤ (D:ℝ)^2*y := mul_le_mul_of_nonneg_right h8 hy.le
    _ ≤ _ := (le_div_iff₀ hy).mp hs

private theorem constant_promised {n D : ℕ} [NeZero n] (hD : 1 ≤ D) (b : Bool) :
    BoundedFraction D (GapRationalProtocol.val (FrontCoarsePay.constBoard n b)) := by
  change BoundedFraction D (Upper.IntervalSolver.gameValue _)
  rw [FrontCoarsePay.const_value]
  cases b
  · exact ⟨0,1,by decide,hD,by norm_num⟩
  · exact ⟨1,1,by decide,hD,by norm_num⟩

/-- The empty transcript cannot estimate two promised games of values 0 and
1. The tapes need not be finite, and the resource bound is not used. -/
theorem first_observation {n D : ℕ} [NeZero n] (hD : 1 ≤ D) {ε q : ℝ} (hε : ε < 1/2)
    (class_ : InputClass) (R : ℕ) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (perf : ∀ A : MatrixInput n, Allowed class_ A →
      BoundedFraction D (GapRationalProtocol.val A) →
      Upper.SparseMatching.Performance μ ask R A q
        {ω | |out ω (observe ask R A ω) - GapRationalProtocol.val A| ≤ ε}) : 0 < R := by
  by_contra! h
  obtain rfl : R = 0 := by omega
  let E (b : Bool) : Set Ω :=
    {ω | |out ω [] - GapRationalProtocol.val (FrontCoarsePay.constBoard n b)| ≤ ε}
  have wins (b : Bool) : MeasurableSet (E b) ∧ 2/3 ≤ μ.real (E b) := by
    have p := perf (FrontCoarsePay.constBoard n b)
      (binary_allowed class_ (FrontCoarsePay.const_binary n b)) (constant_promised hD b)
    exact ⟨p.mwin,p.win⟩
  have dis : Disjoint (E false) (E true) := by
    apply Set.disjoint_left.mpr
    intro ω h₀ h₁
    change |out ω [] - Upper.IntervalSolver.gameValue _| ≤ ε at h₀ h₁
    rw [FrontCoarsePay.const_value] at h₀ h₁
    simp only [Bool.false_eq_true, ↓reduceIte,sub_zero] at h₀
    simp only [↓reduceIte] at h₁
    linarith only [hε,(abs_le.mp h₀).2,(abs_le.mp h₁).1]
  have inc : μ.real (E false ∪ E true) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := μ) (Set.subset_univ (E false ∪ E true)) (measure_ne_top _ _))
  rw [measureReal_union dis (wins true).1] at inc
  linarith only [inc,(wins false).2,(wins true).2]

/-- One large-dimension threshold for every positive cap in the range,
every private probability space and every adaptive estimator on that
promise. The hard batch bound holds even with an input-wise expected
budget and success tested only on inputs with the promised saddle value. -/
theorem uniform (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D : ℕ, 1 ≤ D →
      (D : ℝ)^2 ≤ Real.log n / Real.log (Real.log n) →
      ∀ (class_ : InputClass) (R : ℕ) {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ),
      (∀ A : MatrixInput n, Allowed class_ A →
        BoundedFraction D (GapRationalProtocol.val A) →
        Upper.SparseMatching.Performance μ ask R A (C*n*(Real.log n)^3)
          {ω | |out ω (observe ask R A ω) - GapRationalProtocol.val A| ≤
            1/(2*Real.log n)}) → D^2 ≤ 64*R := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [FareyHardEndToEnd.uniform.{u} C hC, lim.eventually_gt_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp lim).eventually_gt_atTop (0:ℝ)] with n hard hx hy
  change 1 < Real.log (n:ℝ) at hx
  intro _ D hD hsize class_ R Ω _ μ _ ask out perf
  by_cases large : 9 ≤ D
  · let d := D/3
    have d3 : 3 ≤ d := by dsimp only [d]; omega
    have embed : d ≤ D := Nat.div_le_self D 3
    have hR := hard d d3 (shrink hy hsize) class_ R μ ask out (fun A hA hv =>
      perf A hA (weaken embed hv))
    have factor : D ≤ 6*(d-1) := by dsimp only [d]; omega
    calc
      D^2 ≤ (6*(d-1))^2 := Nat.pow_le_pow_left factor _
      _ = 18*(2*(d-1)^2) := by ring
      _ ≤ 18*R := Nat.mul_le_mul_left _ hR
      _ ≤ 64*R := Nat.mul_le_mul_right R (by decide)
  · have rad : 1/(2*Real.log n) < (1:ℝ)/2 := by
      apply (div_lt_div_iff₀ (by linarith : 0 < 2*Real.log n) (by norm_num : (0:ℝ)<2)).mpr
      linarith
    have pos := first_observation hD rad class_ R μ ask out perf
    have bound : D ≤ 8 := by omega
    calc
      D^2 ≤ 8^2 := Nat.pow_le_pow_left bound _
      _ ≤ 64*R := by omega

#print axioms first_observation
#print axioms uniform
end Paper01.FareyClassLower
