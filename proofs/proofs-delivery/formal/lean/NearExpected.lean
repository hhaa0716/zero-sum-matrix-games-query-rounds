import NearModel
import RandomTransfer

/-! Section 10's expectation and private-coin step on the actual entry model.
Input labels may repeat the same binary board: the success guarantee still
applies to each label separately. Only events of the original solver enter
the measurability assumptions. -/
namespace Paper01.NearExpected
open MeasureTheory Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.NearModel Paper01.RandomTransfer
open scoped Classical

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
variable {n : ℕ} [NeZero n]

/-- Average an actual algorithm over independent private coins and any finite
hard family. Truncation skips a whole batch when it would exceed the cutoff. -/
theorem transfer (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : Task) (ε q : ℝ) (R : ℕ) (F : I → MatrixInput n)
    (binary : ∀ i, Binary (F i)) (alg : HasAlgorithm (n:=n) μ t ε R q)
    (risk : ℕ → ℝ)
    (hard : ∀ (B : ℕ) (ask : Rule (Cell n) ℚ)
        (decode : Transcript (Cell n) ℚ → Output t n),
      ((Finset.univ.filter (fun i : I => Good (F i) ε t (decode
        (run (capped ask B) (fun _ p => F i p.1 p.2) R)))).card : ℝ)
        ≤ risk B * (Fintype.card I : ℝ)) :
    0 ≤ q ∧ (7/12 : ℝ) ≤ risk ⌈12*q⌉₊ := by
  obtain ⟨ask,out,perf⟩ := alg
  have hp (i : I) := perf (F i) (binary i)
  constructor
  · let i : I := Classical.choice ‹Nonempty I›
    exact (integral_nonneg (fun w => Nat.cast_nonneg (queryCount (observe ask R (F i) w)))).trans
      (hp i).cost
  · apply average_after_capping μ ask (fun i (p : Cell n) => F i p.1 p.2) R
      (fun i w tr => Good (F i) ε t (out w tr)) q
    · exact fun i => (hp i).mcost
    · exact fun i => (hp i).icost
    · exact fun i => (hp i).cost
    · exact fun i => (hp i).mwin
    · exact fun i => (hp i).win
    · exact fun w => hard _ (ask w) (out w)

#print axioms transfer
end Paper01.NearExpected
