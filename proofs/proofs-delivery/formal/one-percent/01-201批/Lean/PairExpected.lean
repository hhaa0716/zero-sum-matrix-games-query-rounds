import CrossOptimal
import NearExpected

/-! Transfer a finite hard distribution at one carefully chosen dimension to
the original §10 predicate. The private tape and expected query budget may
vary with dimension; the witness dimension may depend on the entire budget. -/
namespace BinaryReduction.PairExpected

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.NearModel Paper01.RandomTransfer MeasureTheory
open CrossOptimal
open scoped Classical
noncomputable section

/-- Only a single cutoff is needed in a counterexample to an advertised
expected budget. Families that repeat the same matrix remain valid tests. -/
def HardAt {n : ℕ} [NeZero n] {I : Type*} [Fintype I] (t : Task) (ε : ℝ)
    (R B : ℕ) (F : I → MatrixInput n) (u : ℝ) : Prop :=
  ∀ (ask : Rule (Cell n) ℚ) (out : Transcript (Cell n) ℚ → Output t n),
    ((Finset.univ.filter (fun i : I => Good (F i) ε t
      (out (run (capped ask B) (fun _ p => F i p.1 p.2) R)))).card : ℝ) ≤
      u * (Fintype.card I : ℝ)

theorem no_algorithm {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [Nonempty I]
    (t : Task) (ε : ℝ) (R : ℕ) (q u : ℝ) (F : I → MatrixInput n)
    (binary : ∀ i, Binary (F i)) (risk : HardAt t ε R ⌈12*q⌉₊ F u)
    (small : u < 7/12) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : ¬ HasAlgorithm (n:=n) μ t ε R q := by
  rintro ⟨ask,out,h⟩
  have perf (i : I) := h (F i) (binary i)
  apply not_le_of_gt small
  refine average_after_capping μ ask (fun i (p : Cell n) => F i p.1 p.2) R
    (fun i w tr => Good (F i) ε t (out w tr)) q u
    (fun i => (perf i).mcost) (fun i => (perf i).icost) (fun i => (perf i).cost)
    (fun i => (perf i).mwin) (fun i => (perf i).win) ?_
  exact fun w => risk (ask w) (out w)

/-- For all tape spaces separately, one common positive dimension
contradicts the purported near-linear budget. -/
def Obstruction (t : Task) (ε : ℝ) (R : ℕ) (q : ℕ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ¬ HasAlgorithm (n:=n) μ t ε R (q n)

theorem obstruction_of_family {n : ℕ} (hn : 0 < n) {I : Type*} [Fintype I] [Nonempty I]
    (t : Task) (ε : ℝ) (R : ℕ) (q : ℕ → ℝ) (u : ℝ) (F : I → MatrixInput n)
    (binary : ∀ i, Binary (F i))
    (risk : letI : NeZero n := ⟨hn.ne'⟩; HardAt t ε R ⌈12*q n⌉₊ F u)
    (small : u < 7/12) : Obstruction t ε R q := by
  let : NeZero n := ⟨hn.ne'⟩
  exact ⟨n, hn, fun μ => no_algorithm t ε R (q n) u F binary risk small μ⟩

theorem necessary {t : Task} {ε : ℝ} {R : ℕ}
    (excludes : R ≤ 200 → ∀ q : ℕ → ℝ, NearLinear q → Obstruction t ε R q)
    (alg : Admissible t ε R) : 201 ≤ R := by
  by_contra! hbad
  obtain ⟨Ω, spaces, μ, prob, q, hq, family⟩ := alg
  let := spaces
  let := prob
  obtain ⟨n,hn,hno⟩ := excludes (by omega) q hq
  let : NeZero n := ⟨hn.ne'⟩
  exact hno (μ n) (family n hn)

/-- A native one-percent conclusion for each task separately. The two least
caps need not coincide. Only the existing 203-batch upper bound is reused. -/
theorem least_window
    (value : ∀ R ≤ 200, ∀ q : ℕ → ℝ, NearLinear q → Obstruction .value (1/200) R q)
    (gap : ∀ R ≤ 200, ∀ q : ℕ → ℝ, NearLinear q → Obstruction .gap (1/100) R q) :
    (∃ r : ℕ, IsLeast {a | Admissible .value (1/200) a} r ∧ 201 ≤ r ∧ r ≤ 203) ∧
    (∃ r : ℕ, IsLeast {a | Admissible .gap (1/100) a} r ∧ 201 ≤ r ∧ r ≤ 203) := by
  obtain ⟨⟨rv,lv,_,uv⟩, ⟨rg,lg,_,ug⟩⟩ := CrossOptimal.one_percent
  exact ⟨⟨rv,lv,necessary (value rv) lv.1,uv⟩,⟨rg,lg,necessary (gap rg) lg.1,ug⟩⟩

#print axioms no_algorithm
#print axioms obstruction_of_family
#print axioms necessary
#print axioms least_window
end
end BinaryReduction.PairExpected
