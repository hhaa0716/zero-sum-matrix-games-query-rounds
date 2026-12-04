import JointTwoLine
import OneBatchRank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The large-dimension threshold for the last assertion of J.4.1 is uniform over
the random tapes, rules, and decoders for both tasks. -/
namespace RankCheck.TwoLineOptimal

open Filter Asymptotics MeasureTheory HiddenPath.Search Paper01 Paper01.Upper
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.Upper.IntervalSolver

universe u

noncomputable def budget (C : ℝ) (n : ℕ) := C * n * (Real.log n)^3
noncomputable def precision (n : ℕ) := 1 / Real.log n
noncomputable def radius (n : ℕ) := 1 / (20 * Real.log n)

private theorem resources {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, 0 < Real.log n ∧ precision n ≤ 1/2 ∧
      2 * (n:ℝ) ≤ budget C n ∧ budget C n < (n:ℝ)^2/3 ∧
      (n:ℝ)/(1 - precision n) + budget C n < (2/3:ℝ) * (n:ℝ)^2 := by
  have small := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (show (0:ℝ)<1 by norm_num)).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc : 0 < 4*C := by linarith
  have hsmall := isLittleO_iff.mp small (one_div_pos.mpr hc)
  have diverges := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hsmall, diverges.eventually_ge_atTop (max 2 (2/C)),
    eventually_ge_atTop (16:ℕ)] with n h ht hn
  let t := Real.log (n:ℝ)
  change max 2 (2/C) ≤ t at ht
  have ht2 : 2 ≤ t := (le_max_left ..).trans ht
  have htC : 2/C ≤ t := (le_max_right ..).trans ht
  have hn16 : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have htpos : 0 < t := by linarith
  have hpow : t^3 ≤ 1/(4*C) * (n:ℝ) := by
    simpa only [t, Function.comp_apply, Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg htpos.le 3), abs_of_pos hnpos] using h
  have hscale : (4*C)*t^3 ≤ n := by
    calc (4*C)*t^3 ≤ (4*C)*(1/(4*C)*(n:ℝ)) := by gcongr
         _ = n := by field_simp
  have hlow : 2 ≤ C*t^3 := calc
    2 ≤ C*t := by simpa [mul_comm] using (div_le_iff₀ hC).mp htC
    _ ≤ C*t^3 := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact le_self_pow₀ (by linarith) (by norm_num)
  have hs : precision n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ht2
  have denom : 0 < 1 - precision n := by linarith
  have hd : (n:ℝ)/(1-precision n) ≤ 2*n := by
    apply (div_le_iff₀ denom).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hnpos.le]
  have hcost := mul_le_mul_of_nonneg_left hscale hnpos.le
  have hlcost := mul_le_mul_of_nonneg_left hlow hnpos.le
  change _ ∧ _ ∧ 2*(n:ℝ) ≤ C*n*t^3 ∧ C*n*t^3 < (n:ℝ)^2/3 ∧
    (n:ℝ)/(1-precision n) + C*n*t^3 < (2/3:ℝ)*(n:ℝ)^2
  refine ⟨htpos,hs,by linarith only [hlcost],?_,?_⟩
  · nlinarith only [hcost, sq_pos_of_pos hnpos]
  · nlinarith only [hd,hcost,mul_le_mul_of_nonneg_left hn16 hnpos.le,sq_pos_of_pos hnpos]

/-- An algorithm fixed before the hidden approximant or the true rational matrix. -/
def Joint (n : ℕ) [NeZero n] (C : ℝ) : Prop :=
  ∃ (ask : Rule (Cell n) ℚ) (read : Transcript (Cell n) ℚ → State (Fin n) (Fin n)),
    ∀ A : MatrixInput n, (∀ i j, 0 ≤ A i j) →
      (∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ 1 ∧ ∀ i j, |(A i j:ℝ)-B i j| ≤ radius n) →
      let t := run ask (fun _ x => A x.1 x.2) 2
      let s := read t
      queryCount t = 2*n-1 ∧ (queryCount t:ℝ) ≤ budget C n ∧
      fullGap (OneBatch.asReal A) s.row s.col ≤ precision n ∧
      |midpoint s-gameValue (OneBatch.asReal A)| ≤ 1/(2*Real.log n)

/-- Rules with at most one batch cannot solve the separate value task on every promised input. -/
def NoValue (n : ℕ) [NeZero n] (C : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ) (b : ℕ), b ≤ 1 →
    ¬ ∀ A : MatrixInput n, OneBatch.promised A →
      SparseMatching.Performance μ ask b A (budget C n)
        {w | |out w (observe ask b A w) - gameValue (OneBatch.asReal A)| ≤ 1/(2*Real.log n)}

/-- The analogous one-batch impossibility for the strategy task, permitting a different rule. -/
def NoStrategy (n : ℕ) [NeZero n] (C : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (Cell n) ℚ) (row col : Ω → Transcript (Cell n) ℚ → Mix (Fin n))
    (b : ℕ), b ≤ 1 → ¬ ∀ A : MatrixInput n, OneBatch.promised A →
      SparseMatching.Performance μ ask b A (budget C n)
        {w | fullGap (OneBatch.asReal A) (row w (observe ask b A w))
            (col w (observe ask b A w)) ≤ precision n}

/-- For every fixed strict-budget constant, one common threshold suffices. The upper
rule works on all hidden approximate-rank-one inputs, while the lower bounds need
only binary rank-at-most-one inputs and apply to worst-input expected cost. -/
theorem exactly_two (C : ℝ) (hC : 0<C) :
    ∃ N : ℕ, 0<N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      Joint n C ∧ NoValue.{u} n C ∧ NoStrategy.{u} n C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (resources hC)
  refine ⟨max 1 N,by omega,?_⟩
  intro n _ hn
  obtain ⟨hx,hs,hu,hv,hg⟩ := hN n (by omega)
  have hr : 0 ≤ radius n := by unfold radius; positivity
  have h1 : 4*radius n ≤ precision n := by
    unfold radius precision
    field_simp
    linarith
  have h2 : 2*radius n ≤ 1/(2*Real.log n) := by
    unfold radius
    field_simp
    linarith
  have hε : 1/(2*Real.log n) < 1/2 := by
    have heq : 1/(2*Real.log n) = precision n/2 := by unfold precision; ring
    linarith
  refine ⟨?_,?_,?_⟩
  · obtain ⟨ask,read,works⟩ := TwoLines.complete n (radius n) hr
    refine ⟨ask,read,?_⟩
    intro A hA hB
    obtain ⟨count,gap,value⟩ := works A hA hB
    dsimp only
    refine ⟨count,?_,gap.trans h1,value.trans h2⟩
    rw [count]
    apply le_trans _ hu
    exact_mod_cast (Nat.sub_le (2*n) 1)
  · intro Ω _ μ _ ask out b hb perf
    exact (not_le.mpr hv) (OneBatch.lower μ n ask out b hb _ _ hε perf)
  · intro Ω _ μ _ ask row col b hb perf
    exact (not_le.mpr hg) (OneBatch.strategy_lower μ n ask row col b hb _ _ (by linarith) perf)

end RankCheck.TwoLineOptimal
