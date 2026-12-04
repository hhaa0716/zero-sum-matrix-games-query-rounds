import DeterministicGuarantees
import SparseMatching

/-! An explicit non-vacuity check at the interface of the two halves. At
each positive dimension the deterministic construction, padded to a single
integer cap, really is a solver in *both* Section 8 interfaces, with the
same rule and the same tape. -/

namespace Paper01.Upper.SparsePrivateWitness

open MeasureTheory HiddenPath.Search HiddenPath.RoundBound
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Paper01.SearchQueryModel
open SparseMatching

noncomputable def cap (s : ℝ) : ℕ := ⌊SparseRates.batchConstant / Real.sqrt s⌋₊

/-- Any deterministic joint family achievable on the original sparse class
at a real cap is also admissible, with matching integer padding, in the
precise probabilistic models of the lower bound. -/
theorem common_witness {d : ℕ} (hd : 2 ≤ d) {s upper : ℝ} {q : ℕ → ℝ} (hs : 0 ≤ s)
    (ach : Achievable d s upper q) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] :
    ∀ n : ℕ, 0 < n → ∃ (ask : Ω n → Rule (Cell n) ℚ) (x y : Ω n → RowOutput n)
      (out : Ω n → Transcript (Cell n) ℚ → ℝ),
      SearchGuarantee (μ n) ask x y ⌊upper⌋₊ s (q n) ∧
      ValueGuarantee (μ n) ask out ⌊upper⌋₊ s (q n) := by
  intro n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨T,rule,row,col,estimate,hT,works⟩ := ach n hn
  apply DeterministicGuarantees.to_guarantees (μ n) hs (Nat.le_floor hT) rule row col estimate
  intro A hA
  obtain ⟨sp⟩ := HardClass.legal_is_sparse hA hd
  obtain ⟨gap, _, hv, hc⟩ := works A sp
  exact ⟨gap, hv, hc⟩

/-- The constructed integer cap itself lies between the lower and upper
real square-root bounds, and a single choice of strategies establishes
both lower-model success guarantees at that cap. -/
theorem attained_cap (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/64) :
    let B := cap s
    let q := entryBudget d s
    Subquadratic q ∧
      (1/(4*Real.sqrt s) < (B:ℝ) ∧ (B:ℝ) ≤ SparseRates.batchConstant/Real.sqrt s) ∧
      ∀ n : ℕ, 0 < n → ∃ (ask : Unit → Rule (Cell n) ℚ) (x y : Unit → RowOutput n)
        (out : Unit → Transcript (Cell n) ℚ → ℝ),
        SearchGuarantee (Measure.dirac ()) ask x y B s (q n) ∧
        ValueGuarantee (Measure.dirac ()) ask out B s (q n) := by
  obtain ⟨hpos,sub,ach,_⟩ := square_root_matching.{0} d hd s hs hs1
  let μ : ∀ _ : ℕ, Measure Unit := fun _ => Measure.dirac ()
  have wit := common_witness hd hs.le ach μ
  have lo : 1/(4*Real.sqrt s) < (cap s:ℝ) := by
    apply search_batch_order μ (entryBudget d s) (cap s) s hs hs1 sub
    intro n hn
    obtain ⟨ask,x,y,out,wx,_⟩ := wit n hn
    exact ⟨ask,x,y,wx⟩
  have up : (cap s:ℝ) ≤ SparseRates.batchConstant/Real.sqrt s := by
    apply Nat.floor_le
    exact div_nonneg hpos.1.le (Real.sqrt_nonneg _)
  exact ⟨sub, ⟨lo,up⟩, wit⟩

#print axioms common_witness
#print axioms attained_cap
end Paper01.Upper.SparsePrivateWitness
