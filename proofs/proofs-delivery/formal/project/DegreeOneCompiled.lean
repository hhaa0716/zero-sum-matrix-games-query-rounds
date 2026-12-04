import DegreeOneProtocol
import DegreeTwoExecutor
import IntervalSolver

/-! The two-batch upper bound of §9 on the original rational payoff oracle,
with one transcript producing both mixed strategies and the value estimate. -/
namespace Paper01.Upper.DegreeOne

open Paper01.Adaptive
open IntervalSolver (Mix)

structure Solution (n : ℕ) where
  row : Mix (Fin n)
  col : Mix (Fin n)
  estimate : ℝ

/-- The simultaneous value-error bound is at most half the requested gap. -/
theorem value_error_scale {s : ℝ} (hs : 0 < s) : 2/(⌈4/s⌉₊:ℝ) ≤ s/2 := by
  have pos : (0:ℝ) < ⌈4/s⌉₊ := by
    exact_mod_cast (Nat.ceil_pos.mpr (by positivity : 0 < 4/s))
  have h := (div_le_iff₀ hs).mp (Nat.le_ceil (4/s))
  apply (div_le_iff₀ pos).mpr
  linarith

/-- Deterministic two-batch rule in the same entry-query model used by the
lower bound. Its query budget holds on every oracle and its two guarantees
hold simultaneously on every original input of hidden degree at most one. -/
theorem compiled_degree_one {n : ℕ} [NeZero n] (s : ℝ) (hs : 0 < s) :
    ∃ (ask : Rule (Fin n × Fin n) ℚ) (read : Transcript (Fin n × Fin n) ℚ → Solution n),
      ∀ A : Fin n × Fin n → ℚ, let h := run ask (fun _ => A) 2
        let Ar := fun i j => (A (i,j) : ℝ)
        queryCount h ≤ (8 + 2*⌈4/s⌉₊)*n ∧
        (Nonempty (Baseline.RealSparse (fun i j => A (i,j)) 1) →
          IntervalSolver.fullGap Ar (read h).row (read h).col ≤ s ∧
          |(read h).estimate - IntervalSolver.gameValue Ar| ≤ 2/(⌈4/s⌉₊:ℝ)) := by
  classical
  apply DegreeTwoExecutor.compile
    (fun A => Nonempty (Baseline.RealSparse (fun i j => A (i,j)) 1))
    (fun (A : Fin n × Fin n → ℚ) (z : Solution n) =>
      let Ar := fun i j => (A (i,j):ℝ)
      IntervalSolver.fullGap Ar z.row z.col ≤ s ∧
        |z.estimate - IntervalSolver.gameValue Ar| ≤ 2/(⌈4/s⌉₊:ℝ))
  obtain ⟨Q₁,first⟩ := two_batches (n := n) (Nat.pos_of_ne_zero (NeZero.ne n)) s hs
  refine ⟨Q₁,?_⟩
  intro B₁
  obtain ⟨Q₂,cost,second⟩ := first (fun i j => B₁ (i,j))
  refine ⟨Q₂,cost,?_⟩
  intro B₂
  obtain ⟨x,y,w,all⟩ := second (fun i j => B₂ (i,j))
  by_cases mixed : x ∈ stdSimplex ℝ (Fin n) ∧ y ∈ stdSimplex ℝ (Fin n)
  · refine ⟨⟨⟨x,mixed.1⟩,⟨y,mixed.2⟩,w⟩,?_⟩
    intro A hA a₁ a₂
    have H := all (fun i j => A (i,j)) hA (fun i j => a₁ (i,j)) (fun i j => a₂ (i,j))
    obtain ⟨X,Y,hX,hY,hg,hv⟩ := H.spec
    have ex : X = ⟨x,mixed.1⟩ := Subtype.ext hX
    have ey : Y = ⟨y,mixed.2⟩ := Subtype.ext hY
    exact ⟨ex ▸ ey ▸ hg,hv⟩
  · let pure : Mix (Fin n) := ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩
    refine ⟨⟨pure,pure,0⟩,?_⟩
    intro A hA a₁ a₂
    have H := all (fun i j => A (i,j)) hA (fun i j => a₁ (i,j)) (fun i j => a₂ (i,j))
    exact (mixed ⟨⟨H.1,H.2.1⟩,⟨H.2.2.1,H.2.2.2.1⟩⟩).elim

#print axioms compiled_degree_one
end Paper01.Upper.DegreeOne

