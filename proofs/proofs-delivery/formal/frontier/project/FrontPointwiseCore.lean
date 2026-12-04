import FrontMainCore
import FrontSearchCore

/-! A lower bound on the actual expected query budget at each sufficiently
large block dimension. The constants are independent of task, rule, and
private tape. -/
namespace Paper01.FrontPointwiseCore
open MeasureTheory BinaryReduction.WholeWindow Paper01.PathCollision Paper01.ValueQueryModel
open Filter

private theorem nonneg {n R : ℕ} [NeZero n] (s q : ℝ) (t : Task)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : HasAlgorithm (n:=n) μ .rational t s R q) : 0 ≤ q := by
  obtain ⟨ask,out,perf⟩ := alg
  let A : MatrixInput n := fun _ _ => 0
  have hp := perf A (show Allowed .rational A by intro i j; constructor <;> norm_num [A])
  exact (integral_nonneg (fun w => Nat.cast_nonneg (α:=ℝ) (Adaptive.queryCount
    (observe ask R A w)))).trans hp.cost

private theorem clean (q Z : ℝ) (hq : 0≤q) (hZ : 24≤Z)
    (hit : (1/12:ℝ) ≤ (⌈12*q⌉₊:ℝ)*(1/Z)) : Z/288 ≤ q := by
  have pos : 0<Z := by linarith
  rw [← div_eq_mul_one_div] at hit
  have lo := (le_div_iff₀ pos).mp hit
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12*q)
  linarith

/-- For a fixed separation there is one threshold in the block alphabet
size that applies to all three tasks and all private algorithms. -/
theorem threshold (h L : ℕ) (hh : 0<h) (hL : 0<L) (s : ℝ)
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (_hm : 2≤m) (R : ℕ) (t : Task) (q : ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      let n := (h*L+1)*m^L
      letI : NeZero n := ⟨(Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))).ne'⟩
      FrontMainCore.Hard h L m R → FrontSearchCore.Hard h L m R s (by omega) →
      HasAlgorithm (n:=n) μ .rational t s R q → (m:ℝ)^L*m/288 ≤ q := by
  have tail := FrontBudget.eventual_mass L (by omega) (FrontSearchCore.mass h L s) (1/2)
    (FrontSearchCore.mass_pos h L hh s hs) (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.1 tail
  refine ⟨max 24 M,?_⟩
  intro m hm hm2 R t q Ω _ μ _
  let n := (h*L+1)*m^L
  have hn : 0<n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  let : NeZero n := ⟨hn.ne'⟩
  change FrontMainCore.Hard h L m R → FrontSearchCore.Hard h L m R s (by omega) →
    HasAlgorithm (n:=n) μ .rational t s R q → (m:ℝ)^L*m/288 ≤ q
  intro hv hg run
  have hq := nonneg (n:=n) s q t μ run
  have h24 : (24:ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left ..) hm)
  have m1 : (1:ℝ) ≤ (m:ℝ)^L := one_le_pow₀ (by linarith) (n:=L)
  have zlarge : (24:ℝ) ≤ (m:ℝ)^L*m := by nlinarith only [h24,mul_le_mul_of_nonneg_right m1 (Nat.cast_nonneg m)]
  apply clean q ((m:ℝ)^L*m) hq zlarge
  by_cases isGap : t = .gap
  · subst t
    obtain ⟨W,fw,nw,A,bounded,hard⟩ := hg
    let := fw
    let := nw
    have needed := FrontTransfer.required_search (n:=n) A R s _ _ bounded hard μ q run
    have small := hM m ((le_max_right ..).trans hm)
    linarith only [needed,small]
  · have bearing : t=.value ∨ t=.both := by cases t <;> simp_all
    obtain ⟨W,fw,nw,A,bounded,sep,coupled⟩ := hv
    let := fw
    let := nw
    have sepd (w : W) : s < FrontTransfer.val (A true w) - FrontTransfer.val (A false w) := by
      linarith only [hs, sep w]
    exact FrontTransfer.required (n:=n) A R s _ bounded sepd coupled μ t bearing q run

end Paper01.FrontPointwiseCore
