import DenseLowerMatch
import DenseQueryUpper

/-! General-matrix batch complexity for the basic §4 algorithm and §8
lower bound. The upper bound uses an input-independent private tape and
counts all reads along any path, including unsuccessful ones. -/
namespace Paper01.Upper.DenseMatching
open Filter HiddenPath.RoundBound DenseBasicSchedule DenseMainSeed DenseLowerMatch
open scoped BigOperators

universe u

noncomputable def batchConstant : ℝ :=
  (28*(Real.sqrt (8/5)/(Real.sqrt (8/5)-1))*Real.sqrt 8)

noncomputable def budget (s : ℝ) (hs : 0<s) (n : ℕ) : ℝ :=
  queries s hs n (DenseExplicit.allowance s hs)

theorem square_root_matching (s : ℝ) (hs : 0<s) (hsmall : s ≤ 1/64) :
    (∀ (n : ℕ) [NeZero n],
      ∃ (ask : Seeds s hs → Paper01.Adaptive.Rule (Fin n × Fin n) ℚ)
        (out : Seeds s hs → Paper01.Adaptive.Transcript (Fin n × Fin n) ℚ → DenseOuter.State n),
        ∀ A, (∀ i j, DenseQueryUpper.input A i j ∈ Set.Icc (0:ℝ) 1) →
          let tr := fun w => Paper01.Adaptive.run (ask w) (fun _ => A) (batches s hs)
          (∀ w, (Paper01.Adaptive.queryCount (tr w):ℝ) ≤ budget s hs n) ∧
          MeasurableSet {w | DenseQueryUpper.correct A s (out w (tr w))} ∧
          5/6 ≤ (law s hs).real {w | DenseQueryUpper.correct A s (out w (tr w))}) ∧
    (batches s hs : ℝ) ≤ batchConstant / Real.sqrt s ∧ Subquadratic (budget s hs) ∧
    AllNecessary.{u} s (1/(4*Real.sqrt s)) := by
  obtain ⟨_,hB,C,hC,hq⟩ := DenseMain.basic_dense_bounds s hs (by linarith)
  refine ⟨?_, hB, ?_, all_necessary s hs hsmall⟩
  · intro n _
    obtain ⟨ask,out,ok⟩ := DenseQueryUpper.public_solver (n:=n) s hs
    refine ⟨ask,out,?_⟩
    intro A hA
    exact ⟨fun w => Nat.cast_le.mpr ((ok A hA).1 w), (ok A hA).2⟩
  · exact basic_budget_subquadratic _ hC hq

#print axioms square_root_matching
end Paper01.Upper.DenseMatching
