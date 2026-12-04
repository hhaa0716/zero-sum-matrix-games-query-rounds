import GapGameLP
import GapExtremeMax
import GapRationalVertex
import GapBoundedCramer

/-! Binary matrix games with a bounded number of row actions have a
value of factorial-bounded denominator, uniformly in the number of columns. -/
namespace Paper01.GapGameDenominator
open Finset Paper01.Upper.IntervalSolver

theorem rectangular {w : ℕ} [NeZero w] {J : Type*} [Fintype J] [Nonempty J]
    (A : Fin w → J → ℤ) (bin : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∃ p q : ℕ, 0 < q ∧ p ≤ q ∧ q ≤ (w+1).factorial ∧
      gameValue (fun i j => (A i j : ℝ)) = (p : ℝ) / q := by
  classical
  obtain ⟨z,hz,zval,zmax⟩ := GapGameLP.optimum A bin
  obtain ⟨x,ex,xmax⟩ := GapExtremeMax.coordinate
    (GapGameLP.compact A) ⟨z,hz⟩ (0 : Fin (w+1))
  have hx : x ∈ GapGameLP.region A := ex.1
  have xv : x 0 = gameValue (fun i j => (A i j : ℝ)) :=
    (le_antisymm (zmax x hx) (xmax z hz)).trans zval
  obtain ⟨sel,hinv,hs⟩ := GapRationalVertex.tight_rows
    (GapGameLP.coeff A) GapGameLP.rhs x ex
  let B : Matrix (Fin (w+1)) (Fin (w+1)) ℤ :=
    Matrix.of (fun i j => GapGameLP.coeff A (sel i) j)
  have budget (i k) : |B i k| ≤ 1 := GapGameLP.coeff_abs_le A bin (sel i) k
  have eqn : ((Int.castRingHom ℝ).mapMatrix B).mulVec x =
      fun i => (GapGameLP.rhs (sel i) : ℝ) := by
    funext i
    exact hs i
  have hh := (GapGameLP.mem_region A x).1 hx
  obtain ⟨p,q,qpos,leq,cap,out⟩ := GapBoundedCramer.coordinate B
    (fun i => GapGameLP.rhs (sel i)) x (0 : Fin (w+1)) budget hinv eqn ⟨hh.1,hh.2.1⟩
  exact ⟨p,q,qpos,leq,by simpa using cap,xv.symm.trans out⟩

/-- Cast-compatible statement for the paper's rational binary input type. -/
theorem rational {w : ℕ} [NeZero w] {J : Type*} [Fintype J] [Nonempty J]
    (A : Fin w → J → ℚ) (bin : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∃ p q : ℕ, 0 < q ∧ p ≤ q ∧ q ≤ (w+1).factorial ∧
      gameValue (fun i j => (A i j : ℝ)) = (p : ℝ) / q := by
  classical
  let B (i : Fin w) (j : J) : ℤ := if A i j = 0 then 0 else 1
  have hB (i j) : B i j = 0 ∨ B i j = 1 := by
    by_cases h : A i j = 0 <;> simp [B,h]
  have eq : (fun i j => (A i j : ℝ)) = (fun i j => (B i j : ℝ)) := by
    funext i j
    rcases bin i j with h|h <;> simp [B,h]
  rw [eq]
  exact rectangular B hB

#print axioms rectangular
#print axioms rational
end Paper01.GapGameDenominator
