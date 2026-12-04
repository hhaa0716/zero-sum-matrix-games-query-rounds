import GapMaskCube
import GapMaskAdaptive

/-! A simultaneous payoff report on the actual local strategy polytopes
cannot leave many first-tier strip entries unread. The pool and report may
depend both on the private tape and on all previous answers. -/
open MeasureTheory HiddenPath.CoinAveraging
namespace Paper01.GapMaskMain
open Adaptive Finset GapMaskCube GapMaskOracle
open scoped Classical
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω] {H : ℕ}

def record (ask : Ω → Rule (I × J) ℚ) (R : ℕ) (ω : Ω) (θ : Bits I J) :
    History I J := history (ask ω) table R θ

def unread (ask : Ω → Rule (I × J) ℚ) (R : ℕ)
    (report : Ω → History I J → Report I J H) (ω : Ω) (θ : Bits I J) : ℕ := by
  letI : DecidableEq (I × J) := Classical.decEq _
  exact ((report ω (record ask R ω θ)).strip \ seen (ask ω) table some R θ).card

def uniformWin (ask : Ω → Rule (I × J) ℚ) (R : ℕ)
    (report : Ω → History I J → Report I J H) (η : ℝ) (ω : Ω) (θ : Bits I J) : Prop :=
  let r := report ω (record ask R ω θ)
  r.valid η ∧ r.good θ η

omit [Fintype I] [Fintype J] in
private theorem table_local : Local (@table I J) some := by
  intro u v c eq
  simp only [table,eq c rfl]

omit [MeasurableSpace Ω] in
/-- Counting statement for the exact adaptive batched transcript and
an arbitrary subset of the successful uniform boards. -/
theorem tape (ask : Ω → Rule (I × J) ℚ) (R : ℕ)
    (report : Ω → History I J → Report I J H) (η : ℝ)
    (ω : Ω) (S : Finset (Bits I J)) (k : ℕ)
    (good : ∀ θ ∈ S, uniformWin ask R report η ω θ)
    (miss : ∀ θ ∈ S, k ≤ unread ask R report ω θ) :
    S.card * 2^k ≤ 2^(Fintype.card (I × J)) := by
  classical
  apply GapMaskAdaptive.packing (ask ω) table some table_local R
    (fun h => (report ω h).strip) S k
  · intro u hu
    simpa [unread,record] using miss u hu
  intro u hu v hv same c hc
  have gu := good u hu
  have gv := good v hv
  change record ask R ω u = record ask R ω v at same
  unfold uniformWin at gu gv
  rw [← same] at gv
  exact (report ω (record ask R ω u)).agree gu.1 gu.2 gv.2 c hc

/-- Under the uniform binary input distribution the joint probability of
simultaneous accuracy and k or more unread target cells is at most 2^(-k).
Measurable subsets of this joint event are enough. -/
theorem missing_risk (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (I × J) ℚ) (R : ℕ)
    (report : Ω → History I J → Report I J H) (η : ℝ) (k : ℕ)
    (event : Bits I J → Set Ω) (meas : ∀ θ, MeasurableSet (event θ))
    (good : ∀ θ ω, ω ∈ event θ → uniformWin ask R report η ω θ)
    (miss : ∀ θ ω, ω ∈ event θ → k ≤ unread ask R report ω θ) :
    (∑ θ, μ.real (event θ)) / (2:ℝ)^(Fintype.card (I × J)) ≤ 1/2^k := by
  classical
  let f (θ : Bits I J) (ω : Ω) := (event θ).indicator (fun _ => (1:ℝ)) ω
  have hf (θ : Bits I J) : Integrable (f θ) μ :=
    (integrable_const (1:ℝ)).indicator (meas θ)
  have point (ω : Ω) : (∑ θ, f θ ω) ≤ (2:ℝ)^(Fintype.card (I × J)) / 2^k := by
    let S := univ.filter (fun θ => ω ∈ event θ)
    have count := tape ask R report η ω S k
      (fun θ h => good θ ω (mem_filter.mp h).2) (fun θ h => miss θ ω (mem_filter.mp h).2)
    have eq : (∑ θ, f θ ω) = (S.card:ℝ) := by
      simp [f, S, Set.indicator_apply]
    rw [eq,le_div_iff₀ (by positivity)]
    exact_mod_cast count
  have bound : (∑ θ, μ.real (event θ)) ≤ (2:ℝ)^(Fintype.card (I × J)) / 2^k := calc
    (∑ θ, μ.real (event θ)) = ∑ θ, ∫ ω, f θ ω ∂μ :=
      sum_congr rfl (fun θ _ => (integral_indicator_one (meas θ)).symm)
    _ = ∫ ω, ∑ θ, f θ ω ∂μ := (integral_finsetSum _ fun θ _ => hf θ).symm
    _ ≤ ∫ _ : Ω, (2:ℝ)^(Fintype.card (I × J)) / 2^k ∂μ :=
      integral_mono (integrable_finsetSum _ fun θ _ => hf θ) (integrable_const _) point
    _ = _ := by simp
  rw [div_le_iff₀ (by positivity)]
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using bound

/-- If each input has a measurable good event of probability greater than
one half, at least one successful path has read every distinct entry of
its first-tier strips. -/
theorem necessary (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (I × J) ℚ) (R : ℕ)
    (report : Ω → History I J → Report I J H) (η : ℝ)
    (event : Bits I J → Set Ω) (meas : ∀ θ, MeasurableSet (event θ))
    {p : ℝ} (hp : 1/2 < p) (win : ∀ θ, p ≤ μ.real (event θ))
    (good : ∀ θ ω, ω ∈ event θ → uniformWin ask R report η ω θ) :
    ∃ θ ω, ω ∈ event θ ∧ unread ask R report ω θ = 0 := by
  classical
  by_contra! hn
  have risk := missing_risk μ ask R report η 1 event meas good
    (fun θ ω h => Nat.one_le_iff_ne_zero.mpr (hn θ ω h))
  have per : (∑ _ : Bits I J, p) ≤ ∑ θ, μ.real (event θ) :=
    sum_le_sum (fun θ _ => win θ)
  have eq : (∑ _ : Bits I J, p) = (2:ℝ)^(Fintype.card (I × J)) * p := by
    simp [Bits, nsmul_eq_mul]
  rw [eq] at per
  rw [div_le_iff₀ (by positivity)] at risk
  simp only [pow_one] at risk
  have pos : (0:ℝ) < 2^(Fintype.card (I × J)) := by positivity
  linarith only [mul_lt_mul_of_pos_left hp pos, per, risk]

/-- In particular an absolute worst-case entry budget Q must be at
least the guaranteed size m of the union of the realized base lines. -/
theorem paid (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (I × J) ℚ) (R : ℕ)
    (report : Ω → History I J → Report I J H) (η : ℝ)
    (event : Bits I J → Set Ω) (meas : ∀ θ, MeasurableSet (event θ))
    {p : ℝ} (hp : 1/2 < p) (win : ∀ θ, p ≤ μ.real (event θ))
    (good : ∀ θ ω, ω ∈ event θ → uniformWin ask R report η ω θ)
    (m Q : ℕ) (size : ∀ θ ω, ω ∈ event θ → m ≤ (report ω (record ask R ω θ)).strip.card)
    (budget : ∀ θ ω, ω ∈ event θ → queryCount (record ask R ω θ) ≤ Q) : m ≤ Q := by
  classical
  obtain ⟨θ,ω,h,empty⟩ := necessary μ ask R report η event meas hp win good
  let _ : DecidableEq (I × J) := Classical.decEq _
  let d := (report ω (record ask R ω θ)).strip
  let s := seen (ask ω) table some R θ
  change (d \ s).card = 0 at empty
  have sub : d ⊆ s := by
    intro c hc
    by_contra hn
    have bad := mem_sdiff.mpr ⟨hc, hn⟩
    rw [Finset.card_eq_zero.mp empty] at bad
    exact notMem_empty c bad
  exact (size θ ω h).trans ((card_le_card sub).trans
    ((seen_le_paid (ask ω) table some R θ).trans (budget θ ω h)))

#print axioms tape
#print axioms missing_risk
#print axioms necessary
#print axioms paid
end
end Paper01.GapMaskMain
