import DenseSampling

/-! Finite-dimensional separation step of article 01, §2. A bound on all
normalized linear tests produces a single set of weights which works for
all matrix rows simultaneously. -/
namespace Paper01.DenseSampling
open Finset
open scoped Pointwise
variable {I J K T : Type*}

private theorem dot_normalize [Fintype I] (z x : I → ℝ) (c : ℝ) :
    dot (fun i => z i / c) x = dot z x / c := by
  unfold dot
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  ring

private theorem unnormalized_test [Fintype I] [Nonempty K]
    (col : K → I → ℝ) (target : I → ℝ) (δ : ℝ)
    (test : ∀ z : I → ℝ, (∑ i, |z i|) ≤ 1 →
      ∃ a, dot z target ≤ dot z (col a) + δ)
    (z : I → ℝ) :
    ∃ a, dot z target ≤ dot z (col a) + δ*(∑ i, |z i|) := by
  let C := ∑ i, |z i|
  have hC : 0 ≤ C := sum_nonneg fun i _ => abs_nonneg (z i)
  rcases hC.eq_or_lt with h | h
  · have zero (i : I) : z i = 0 := abs_eq_zero.mp (le_antisymm
      ((single_le_sum (fun j _ => abs_nonneg (z j)) (mem_univ i)).trans h.ge) (abs_nonneg _))
    exact ⟨Classical.choice ‹Nonempty K›, by simp [dot, zero]⟩
  · have normalized : (∑ i, |z i / C|) ≤ 1 := by
      simp_rw [abs_div, abs_of_pos h, ← sum_div]
      exact (div_self h.ne').le
    obtain ⟨a, ha⟩ := test _ normalized
    rw [dot_normalize, dot_normalize] at ha
    refine ⟨a, ?_⟩
    have hscaled := mul_le_mul_of_nonneg_right ha h.le
    rw [add_mul, div_mul_cancel₀ _ h.ne', div_mul_cancel₀ _ h.ne'] at hscaled
    exact hscaled

/-- Every linear functional on coordinate vectors has the expected signed
coefficient expansion. -/
private theorem coordinates [Fintype I] [DecidableEq I]
    (l : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    l x = dot (fun i => l (Pi.single i 1)) x := by
  have decomp : x = ∑ i, x i • (Pi.single i 1 : I → ℝ) := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (univ_sum_single x).symm
  calc
    l x = l (∑ i, x i • (Pi.single i 1 : I → ℝ)) := congrArg l decomp
    _ = dot (fun i => l (Pi.single i 1)) x := by simp [dot, mul_comm]
/-- Dual estimates imply a convex combination of the sampled columns
approximating the target in every coordinate, with the same tolerance. -/
theorem weights_of_dual_tests [Fintype I] [Fintype K] [Nonempty K]
    (col : K → I → ℝ) (target : I → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (test : ∀ z : I → ℝ, (∑ i, |z i|) ≤ 1 →
      ∃ a, dot z target ≤ dot z (col a) + δ) :
    ∃ w : K → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧
      ∀ i, |target i - ∑ a, w a * col a i| ≤ δ := by
  classical
  let B : (K → ℝ) →ₗ[ℝ] (I → ℝ) := ∑ a, (LinearMap.proj (R := ℝ) a).smulRight (col a)
  have hB (w : K → ℝ) (i : I) : B w i = ∑ a, w a * col a i := by
    simp [B, LinearMap.sum_apply, Finset.sum_apply]
  let P := B '' (stdSimplex ℝ K)
  let Q := Set.Icc (fun _ : I => -δ) (fun _ => δ)
  have hp : IsCompact P := (isCompact_stdSimplex ℝ K).image B.continuous_on_pi
  have hq : IsCompact Q := isCompact_Icc
  have pc : Convex ℝ P := (convex_stdSimplex ℝ K).linear_image B
  have qc : Convex ℝ Q := convex_Icc _ _
  have memP (a : K) : col a ∈ P := by
    refine ⟨Pi.single a 1, ?_, ?_⟩
    · exact ⟨fun j => by simp [Pi.single_apply]; positivity, by simp [Pi.single_apply]⟩
    · funext i
      simp [hB, Pi.single_apply, ite_mul]
  have inside : target ∈ P + Q := by
    by_contra outside
    obtain ⟨l, r, hl, hr⟩ := geometric_hahn_banach_closed_point (pc.add qc) (hp.add hq).isClosed outside
    let z (i : I) := l (Pi.single i 1)
    let e (i : I) : ℝ := if 0 ≤ z i then δ else -δ
    have he : e ∈ Q := by
      constructor <;> intro i <;> dsimp [e] <;> split <;> linarith
    have signedDot : dot z e = δ * ∑ i, |z i| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp [e]
      split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h, lt_of_not_ge, mul_comm]
    obtain ⟨a, ha⟩ := unnormalized_test col target δ test z
    have upper := hl (col a + e) (Set.add_mem_add (memP a) he)
    rw [map_add, coordinates l (col a), coordinates l e] at upper
    rw [coordinates l target] at hr
    change dot z (col a) + dot z e < r at upper
    change r < dot z target at hr
    linarith
  obtain ⟨b, ⟨w, hw, rfl⟩, e, he, eq⟩ := inside
  refine ⟨w, hw.1, hw.2, fun i => ?_⟩
  have hi := congrFun eq i
  change B w i + e i = target i at hi
  rw [hB] at hi
  exact abs_le.mpr ⟨by linarith [he.1 i], by linarith [he.2 i]⟩

/-- Deterministic matrix form of the simultaneous column-sampling guarantee.
Weights are indexed by sample positions, so repeated draws are allowed. -/
theorem column_sample_weights [Fintype I] [Fintype J] [Fintype K] [Nonempty K]
    (A : I → J → ℝ) (rangeA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (p u : J → ℝ) (D δ : ℝ)
    (hD : 0 < D) (hδ : 0 ≤ δ) (nonneg : ∀ j, 0 ≤ u j)
    (dom : ∀ j, u j ≤ D*p j) (total : ∑ j, u j ≤ 1)
    (sample : K → J) (test : T → J → ℝ)
    (hit : ∀ t j, δ/(4*D) ≤ ∑ c ∈ univ.filter (fun c => test t j < test t c), p c →
      ∃ a, test t j < test t (sample a))
    (net : ∀ z : I → ℝ, (∑ i, |z i|) ≤ 1 →
      ∃ t, ∀ j, |dot z (fun i => A i j) - test t j| ≤ δ/8) :
    ∃ w : K → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = ∑ j, u j ∧
        ∀ i, |(∑ j, u j * A i j) - ∑ a, w a * A i (sample a)| ≤ δ := by
  classical
  let m := ∑ j, u j
  have hm : 0 ≤ m := sum_nonneg fun j _ => nonneg j
  let target (i : I) := ∑ j, u j * A i j
  let col (a : K) (i : I) := m * A i (sample a)
  have dual (z : I → ℝ) (hz : (∑ i, |z i|) ≤ 1) :
      ∃ a, dot z target ≤ dot z (col a) + δ := by
    let f (j : J) := dot z (fun i => A i j)
    have bound (j : J) : |f j| ≤ 1 := by
      calc
        _ ≤ ∑ i, |z i * A i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |z i| := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (rangeA i j).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (rangeA i j).2
        _ ≤ _ := hz
    obtain ⟨a, ha⟩ := column_hitting_transfer p u D δ hD hδ nonneg dom total sample test hit f bound (net z hz)
    have expandTarget : dot z target = ∑ j, u j * f j := by
      simp only [dot, target, f, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    have expandCol : dot z (col a) = m * f (sample a) := by
      simp only [dot, col, f, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    exact ⟨a, by rwa [expandTarget, expandCol]⟩
  obtain ⟨w, hw, mass, err⟩ := weights_of_dual_tests col target δ hδ dual
  refine ⟨fun a => m * w a, fun a => mul_nonneg hm (hw a), ?_, fun i => ?_⟩
  · rw [← mul_sum, mass, mul_one]
  · convert err i using 2
    dsimp [col, target]
    congr 1
    exact sum_congr rfl fun a _ => by ring

#print axioms column_sample_weights
end Paper01.DenseSampling
