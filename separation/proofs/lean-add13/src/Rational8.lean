import RationalLaw

/-! The exact program of Theorem 8, with rational probabilities on a
    finite tape, the same pathwise bounds, and probability at least 3/4.
    This statement concerns query and batch costs, not the bit complexity
    of solving the LP or representing real outputs. -/
namespace Review.Manuscript.FiniteLaw
open Batch2 Finset Bandit Complexity MeasureTheory BinaryReduction.WholeWindow
open Paper01.ValueQueryModel Paper01.Upper.OutputMatch
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.Upper.IntervalSolver Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open scoped Classical
noncomputable section
variable {n R : ℕ} [NeZero n] {s q : ℝ} {D : InputClass}

def RationalTape (n : ℕ) [NeZero n] (D : InputClass) (s : ℝ) (R : ℕ) (q : ℝ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℚ), (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
    ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output .both n),
      ∀ A : MatrixInput n, Allowed D A →
      (∀ w, let tr := observe ask R A w
            (addresses tr).card = queryCount tr ∧ (queryCount tr:ℝ) ≤ q) ∧
      3/4 ≤ ∑ w ∈ univ.filter (fun w => Good A s .both (out w (observe ask R A w))), p w

theorem convert_tape (h : Exact n D s R q) : RationalTape n D s R q := by
  obtain ⟨Ω,fi,m,μ,prob,sg,ask,out,ok⟩ := h
  have tot : ∑ w, μ.real {w} = 1 := by rw [sum_measureReal_singleton,coe_univ,probReal_univ]
  obtain ⟨p,hp,ps,keep⟩ := preserve (fun w => μ.real {w}) (fun _ => measureReal_nonneg) tot (3/4)
  refine ⟨Ω,fi,p,hp,ps,ask,out,fun A ha => ⟨(ok A ha).1,keep _ ?_⟩⟩
  rw [sum_measureReal_singleton]
  simpa using (ok A ha).2

theorem theorem8 (n : ℕ) [NeZero n] (D : InputClass) (hs : 0 < s) (hu : s < 1) :
    ∃ R : ℕ, R ≤ duration n s ∧
      (R:ℝ) ≤ 100000000002 * Dcost n s ∧
      RationalTape n D s R (↑(min (n^2) (2*n*duration n s))) := by
  obtain ⟨R,hr,h⟩ := Direct.precise n D hs hu
  exact ⟨R,hr,(Nat.cast_le.mpr hr).trans (time_le n hs hu),convert_tape h⟩

#print axioms convert_tape
#print axioms theorem8
end
end Review.Manuscript.FiniteLaw
