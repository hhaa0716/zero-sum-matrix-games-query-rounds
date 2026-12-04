import FareyHardParameters
import FareyHardBoard
import FareyHardRisk

/-! The bounded-denominator lower bound in the paper's private-tape
entry-query model. The estimator sees only the transcript on the actual
input. The cost bound and success probability are needed only on the
promised class. The dimension cutoff is uniform in the denominator cap,
the choice of input class and every component of the estimator. -/
namespace Paper01.FareyHardEndToEnd
open Filter MeasureTheory Adaptive ValueQueryModel NearSimulation
open BinaryReduction.WholeWindow

universe u

/-- The two neighboring value intervals are disjoint at the stated radius. -/
private theorem separated {D : ℕ} (hD : 3 ≤ D) {x : ℝ}
    (hy : 1 ≤ Real.log x) (hsize : (D : ℝ)^2 ≤ x/(8*Real.log x)) :
    2*(1/(2*x)) < 1/((D : ℝ)-1) - 1/(D : ℝ) := by
  have hd : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have den : 0 < (D : ℝ)*((D : ℝ)-1) := mul_pos (by linarith) (by linarith)
  have dsq : (D : ℝ)^2 ≤ x :=
    (le_mul_of_one_le_right (sq_nonneg _) (by linarith : 1 ≤ 8*Real.log x)).trans
      ((le_div_iff₀ (by linarith : 0 < 8*Real.log x)).mp hsize)
  calc
    2*(1/(2*x)) = 1/x := by ring
    _ < 1/((D : ℝ)*((D : ℝ)-1)) :=
      one_div_lt_one_div_of_lt den (by nlinarith only [dsq,hd])
    _ = _ := by
      have d0 : (D : ℝ) ≠ 0 := by linarith
      have d1 : (D : ℝ)-1 ≠ 0 := by linarith
      field_simp
      ring

/-- The eventual cutoff depends only on the expected-work constant.
For binary inputs, and also for rational inputs in the unit interval,
the promise is imposed on the actual saddle value. Costs count entries
with multiplicity and are averaged on each individual input. -/
theorem uniform (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D : ℕ, 3 ≤ D →
      (D : ℝ)^2 ≤ Real.log n / (8*Real.log (Real.log n)) →
      ∀ (class_ : InputClass) (R : ℕ) {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ),
      (∀ A : MatrixInput n, Allowed class_ A →
        GapRationalReadout.BoundedFraction D (GapRationalProtocol.val A) →
        Upper.SparseMatching.Performance μ ask R A (C*n*(Real.log n)^3)
          {ω | |out ω (observe ask R A ω) - GapRationalProtocol.val A| ≤
            1/(2*Real.log n)}) →
      2*(D-1)^2 ≤ R := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [FareyHardParameters.uniform C hC,
    (Real.tendsto_log_atTop.comp lim).eventually_ge_atTop (1 : ℝ)] with n pars hy
  intro _ D hD hsize class_ R Ω _ μ _ ask out perf
  let N := n/D
  let r := (D-1)^2
  let t := NearAsymptotics.size N r
  let p := NearExpectedRates.collision N r
  let q := C*n*(Real.log n)^3
  have param := pars D hD hsize
  have fit : r < N := param.fit
  let _ : NeZero D := ⟨by omega⟩
  let _ : NeZero N := ⟨by omega⟩
  have pad : N*D ≤ n := Nat.div_mul_le_self n D
  have hD2 : 2 ≤ D := by omega
  let G (b : Bool) (w : World N) : MatrixInput n :=
    FareyHardBoard.liftBoard pad (NearBoards.board r t w.1 w.2 b)
  have cells (b : Bool) (w : World N) (c : Cell n) :
      G b w c.1 c.2 = FareyHardBoard.response pad c
        (NearSimulation.real r t b w (FareyHardBoard.baseCell pad c)) :=
    FareyHardBoard.cell_eq pad _ c
  have gap (w : World N) : 2*(1/(2*Real.log n)) <
      GapRationalProtocol.val (G true w) - GapRationalProtocol.val (G false w) := by
    dsimp only [G]
    rw [FareyHardBoard.strong_value hD2 pad param.thresholds,
      FareyHardBoard.weak_value hD2 pad param.thresholds]
    exact separated hD hy hsize
  have performance (b : Bool) (w : World N) :=
    perf (G b w) (binary_allowed class_ (FareyHardBoard.binary pad _)) (by
      obtain ⟨v,hv,eq⟩ := FareyHardBoard.promised hD2 pad param.thresholds w.1 w.2 b
      change |GapRationalProtocol.val (G b w)-v| ≤ 0/2 at eq
      have hval : GapRationalProtocol.val (G b w) = v := by
        exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using eq))
      exact hval.symm ▸ hv)
  by_contra fail
  have deadline : R ≤ 2*r-1 := by change ¬ 2*r ≤ R at fail; omega
  have impossible := (FareyHardRisk.value t param.thresholds fit R deadline p
    param.nonnegative param.ratios G (FareyHardBoard.baseCell pad)
    (FareyHardBoard.response pad) cells (1/(2*Real.log n)) gap μ q ask out performance).2
  have cap : 2*(⌈12*q⌉₊ : ℝ)*p < 1/12 := param.cap
  linarith only [cap, impossible]

#print axioms uniform
end Paper01.FareyHardEndToEnd
