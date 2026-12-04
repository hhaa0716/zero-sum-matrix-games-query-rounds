import IntervalSolver
import SearchQueryModel

/-! A common mathematical specification for the upper and lower bounds.
The row and column distributions are unchanged by the conversions. -/
open HiddenPath
open Paper01.Upper.IntervalSolver
open Finset

namespace Paper01.Upper.OutputMatch

variable {I J : Type} [Fintype I] [Fintype J]

def lowerModelStrategy (x : Mix I) : Search.Mixed I :=
  ⟨x.val, x.property.1, x.property.2⟩

def upperModelStrategy (x : Search.Mixed I) : Mix I :=
  ⟨x.weight, x.nonneg, x.total⟩

/-- A rational saddle certificate in the lower bound yields the same
maximin value that the upper algorithm approximates. -/
theorem certified_value {A : I → J → ℚ} {v : ℚ} (h : HasValue A v) :
    gameValue (fun i j => (A i j : ℝ)) = (v : ℝ) := by
  obtain ⟨x,y,hx,hy⟩ := h
  have lo : lower (fun i j => (A i j : ℝ)) (upperModelStrategy (Search.lift x)) v := by
    intro j
    change (v : ℝ) ≤ Search.mean (Search.lift x) (fun i => (A i j : ℝ))
    rw [Search.mean_lift x (fun i => A i j)]
    exact_mod_cast hx j
  have hi : upper (fun i j => (A i j : ℝ)) (upperModelStrategy (Search.lift y)) v := by
    intro i
    change Search.mean (Search.lift y) (fun j => (A i j : ℝ)) ≤ (v:ℝ)
    rw [Search.mean_lift y (A i)]
    exact_mod_cast hy i
  have H := bounds_value lo hi
  exact le_antisymm H.2 H.1

/-- A full saddle gap bound implies both of the lower bound's original
unilateral deviation inequalities at exactly the same precision. -/
theorem fullGap_implies_ordinary [Nonempty I] [Nonempty J]
    (A : I → J → ℝ) (x : Mix I) (y : Mix J) (s : ℝ) (hg : fullGap A x y ≤ s) :
    Search.OrdinaryNash A (lowerModelStrategy x) (lowerModelStrategy y) s := by
  let H := univ.sup' univ_nonempty (fun i => mean y (A i))
  let L := univ.inf' univ_nonempty (fun j => mean x (fun i => A i j))
  have row (i : I) : mean y (A i) ≤ H := le_sup' (fun k => mean y (A k)) (mem_univ i)
  have col (j : J) : L ≤ mean x (fun i => A i j) :=
    inf'_le (fun k => mean x (fun i => A i k)) (mem_univ j)
  have up : mean x (fun i => mean y (A i)) ≤ H := by simpa using mean_mono x row
  have down : L ≤ mean x (fun i => mean y (A i)) := by
    rw [mean_swap]
    simpa using mean_mono y col
  change H - L ≤ s at hg
  change (∀ i, mean y (A i) ≤ mean x (fun i => mean y (A i)) + s) ∧
    (∀ j, mean x (fun i => mean y (A i)) - s ≤ mean x (fun i => A i j))
  exact ⟨fun i => by linarith [row i], fun j => by linarith [col j]⟩

/-- A single output satisfying the strong upper-bound specification meets
the two lower-bound accuracy tests on each of the promised hard matrices. -/
theorem passes_both_tests [Nonempty I] [Nonempty J]
    {A : I → J → ℚ} {value : ℚ} (cert : HasValue A value)
    (x : Mix I) (y : Mix J) (estimate s : ℝ) (hs : 0 ≤ s)
    (spec : fullGap (fun i j => (A i j : ℝ)) x y ≤ s ∧
      |estimate - gameValue (fun i j => (A i j : ℝ))| ≤ s/2) :
    Search.OrdinaryNash (fun i j => (A i j : ℝ)) (lowerModelStrategy x) (lowerModelStrategy y) s ∧
    |estimate - (value : ℝ)| ≤ s := by
  refine ⟨fullGap_implies_ordinary _ _ _ _ spec.1, ?_⟩
  have he := spec.2
  rw [certified_value cert] at he
  linarith

#print axioms passes_both_tests
end Paper01.Upper.OutputMatch
