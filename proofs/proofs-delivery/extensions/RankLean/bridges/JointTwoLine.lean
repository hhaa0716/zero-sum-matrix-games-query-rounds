import TwoLinesOriginal
import IntervalSolver

namespace RankCheck.TwoLines
open Paper01.Adaptive Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def pureAction (a : Fin n) : Mix (Fin n) :=
  ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩

omit [NeZero n] in theorem mean_action (a : Fin n) (f : Fin n → ℝ) :
    mean (pureAction a) f = f a := by
  simp [mean,pureAction,Pi.single_apply,ite_mul]

def report (v : Output n) : State (Fin n) (Fin n) :=
  ⟨v.lo,v.hi,pureAction v.row,pureAction v.col⟩

/-- Public deterministic two-batch rule and same-run value/strategy decoder,
in the original model with its original maximin and full-gap definitions.
The algorithm is fixed before either the true matrix or the hidden witness. -/
theorem complete (n : ℕ) [NeZero n] (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ (rule : Rule (Cell n) ℚ) (read : Hist n → State (Fin n) (Fin n)),
      ∀ (A : Fin n → Fin n → ℚ), (∀ i j, 0 ≤ A i j) →
        (∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ 1 ∧ ∀ i j, |(A i j:ℝ)-B i j| ≤ δ) →
        let t := Paper01.Adaptive.run rule (fun _ x => A x.1 x.2) 2
        let s := read t
        queryCount t = 2*n-1 ∧ fullGap (fun i j => (A i j:ℝ)) s.row s.col ≤ 4*δ ∧
          |midpoint s - gameValue (fun i j => (A i j:ℝ))| ≤ 2*δ := by
  let o : Fin n := 0
  refine ⟨ask o, fun t => report (decoder δ o t), ?_⟩
  intro A hA hB
  let v := decoder δ o (demo A o 2)
  obtain ⟨hc,hl,hu,_,hw⟩ := run_certified A δ hδ o hA hB
  change queryCount (demo A o 2) = _ ∧ fullGap _ (report v).row (report v).col ≤ _ ∧ _
  refine ⟨hc, ?_⟩
  have hs : sound (fun i j => (A i j:ℝ)) (report v) := by
    refine ⟨fun j => ?_, fun i => ?_⟩
    · change (v.lo : ℝ) ≤ mean (pureAction v.row) _
      rw [mean_action]
      exact Rat.cast_le.mpr (hl j)
    · change mean (pureAction v.col) _ ≤ v.hi
      rw [mean_action]
      exact hu i
  obtain ⟨hg,hv⟩ := output_guarantee hs (s := 4*δ) hw
  refine ⟨hg, ?_⟩
  calc _ ≤ 4*δ/2 := hv
       _ = 2*δ := by ring

end
end RankCheck.TwoLines
