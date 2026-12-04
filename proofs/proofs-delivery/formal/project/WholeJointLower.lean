import NearMain

/-! A joint solver need only have measurable costs and a measurable *joint*
success event. On each fixed tape, every joint win on the finite hard family
is a value win. Apply this counting observation before averaging over tapes. -/
namespace BinaryReduction.WholeJointLower

open MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper Paper01.NearAsymptotics Paper01.NearExpectedRates
open scoped Classical

abbrev Output (n : ℕ) := ℝ × NearModel.Output .gap n

def Good {n : ℕ} [NeZero n] (A : MatrixInput n) (s : ℝ) (out : Output n) : Prop :=
  NearModel.Good A (s/2) .value out.1 ∧ NearModel.Good A s .gap out.2

def HasAlgorithm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} [NeZero n]
    (s : ℝ) (R : ℕ) (q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output n),
    ∀ A : MatrixInput n, NearModel.Binary A → SparseMatching.Performance μ ask R A q
      {w | Good A s (out w (observe ask R A w))}

def Family {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (s : ℝ) (B : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ n (hn : 0<n), letI : NeZero n := ⟨hn.ne'⟩
    HasAlgorithm (n:=n) (μ n) s (B n) (q n)

private theorem cost_lower {n r R : ℕ} [NeZero n] {s q : ℝ} (sep : (r:ℝ)*s<1)
    (dim : Dimension n r (1-(r:ℝ)*s)) (batches : R ≤ 2*r-1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : HasAlgorithm (n:=n) μ s R q) :
    (1/(1152*(r:ℝ)))*(n:ℝ)^(1+1/(r:ℝ)) ≤ q := by
  classical
  obtain ⟨ask,out,perf⟩ := alg
  let I := Bool × NearSimulation.World n
  let F (i : I) := NearBoards.board r (size n r) i.2.1 i.2.2 i.1
  have hp (i : I) := perf (F i) (NearBoards.binary _ _ _ _ _)
  have hr : 0 < (r:ℝ) := by exact_mod_cast dim.thresholds.positive
  have separated : 2*(s/2) < 1/(r:ℝ) := (lt_div_iff₀ hr).mpr (by linarith only [sep])
  apply conclude dim
  · let i : I := Classical.choice inferInstance
    exact (integral_nonneg (fun w => Nat.cast_nonneg (queryCount (observe ask R (F i) w)))).trans
      (hp i).cost
  · apply RandomTransfer.average_after_capping μ ask (fun i (p : Cell n) => F i p.1 p.2) R
      (fun i w tr => Good (F i) s (out w tr)) q
    · exact fun i => (hp i).mcost
    · exact fun i => (hp i).icost
    · exact fun i => (hp i).cost
    · exact fun i => (hp i).mwin
    · exact fun i => (hp i).win
    · intro w
      have hard := NearRisk.hard_value r (size n r) dim.thresholds dim.fit R ⌈12*q⌉₊
        batches (s/2) (collision n r) dim.nonnegative dim.ratios separated (ask w)
        (fun tr => (out w tr).1)
      apply le_trans _ hard
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩

/-- Dimension-independent batch caps for joint success on binary inputs obey
the same lower bound as value estimation with tolerance s/2. -/
theorem lower {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (s : ℝ) (hs : 0<s) (hs4 : s<1/4)
    (R : ℕ) (q : ℕ → ℝ) (hq : NearModel.NearLinear q) (h : Family μ s (fun _ => R) q) :
    2*⌈1/s⌉₊-2 ≤ R := by
  obtain ⟨hr,hτ,heq,_⟩ := Near.Ceil.precision hs (by linarith)
  let r := Near.Ceil.forPrecision s
  have hr0 : 0 < r := by change 0 < Near.Ceil.forPrecision s; omega
  obtain ⟨N,hN⟩ := eventually_dimension hr0 (sub_pos.mpr hτ)
  obtain ⟨M,hM⟩ := NearRates.small hq
    (show 0<1/(r:ℝ) by positivity) (show (0:ℝ)<1/(1152*(r:ℝ)) by positivity)
  let n := max (max N M) 1
  have hnN : N ≤ n := le_trans (le_max_left ..) (le_max_left ..)
  have hnM : M ≤ n := le_trans (le_max_right ..) (le_max_left ..)
  have hn0 : 0 < n := Nat.succ_le_iff.mp (le_max_right (max N M) 1)
  let _ : NeZero n := ⟨hn0.ne'⟩
  rw [← heq]
  by_contra! bad
  have cap : R ≤ 2*r-1 := by change R ≤ 2*Near.Ceil.forPrecision s-1; omega
  exact (not_lt_of_ge (cost_lower hτ (hN n hnN) cap (μ n) (h n hn0))) (hM n hnM)

#print axioms lower
end BinaryReduction.WholeJointLower
