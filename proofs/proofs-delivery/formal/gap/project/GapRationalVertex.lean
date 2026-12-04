import GapRationalDirectional
import GapRationalMinor

/-! A vertex of a finite integral inequality system has a square nonsingular
certificate consisting solely of its tight inequalities. -/
namespace Paper01.GapRationalVertex
open Set Finset Matrix

theorem tight_rows {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : I → J → ℤ) (b : I → ℤ) (x : J → ℝ)
    (extreme : x ∈ ({y | ∀ i, ∑ j, (A i j : ℝ) * y j ≤ (b i : ℝ)} :
      Set (J → ℝ)).extremePoints ℝ) :
    ∃ sel : J → I, (Matrix.of (fun i j => A (sel i) j)).det ≠ 0 ∧
      ∀ i, ∑ j, (A (sel i) j : ℝ) * x j = (b (sel i) : ℝ) := by
  classical
  let Active := { i : I // ∑ j, (A i j : ℝ) * x j = (b i : ℝ) }
  let B : Matrix Active J ℤ := Matrix.of fun i => A i.val
  have trivial (d : J → ℝ) (ann : ∀ i, ∑ j, (B i j : ℝ) * d j = 0) : d = 0 := by
    apply direction_zero (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ)) x extreme d
    exact fun i hi => ann (⟨i, hi⟩ : Active)
  obtain ⟨sel, det⟩ := GapRationalMinor.exists_int_minor B trivial
  exact ⟨fun i => (sel i).val, det, fun i => (sel i).property⟩

#print axioms tight_rows
end Paper01.GapRationalVertex
