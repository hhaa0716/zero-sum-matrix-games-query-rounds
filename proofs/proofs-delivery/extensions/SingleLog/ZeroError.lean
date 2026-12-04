import GameAlternative
import IntervalSolver

/-! The zero-error verification from §5. Given any proposed pair, exact
payoffs on its supported lines allow the submitted gap to be checked. A
rejected candidate is replaced by an exact saddle of the full finite game. -/

namespace Paper01.Upper.ZeroError

open Finset IntervalSolver
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def lo (A : I → J → ℝ) (x : Mix I) : ℝ :=
  univ.inf' univ_nonempty (fun j => mean x (fun i => A i j))

def hi (A : I → J → ℝ) (y : Mix J) : ℝ :=
  univ.sup' univ_nonempty (fun i => mean y (A i))

def certificate (A : I → J → ℝ) (x : Mix I) (y : Mix J) : State I J :=
  ⟨lo A x, hi A y, x, y⟩

theorem certificate_sound (A : I → J → ℝ) (x : Mix I) (y : Mix J) :
    sound A (certificate A x y) := by
  constructor
  · exact fun j => inf'_le _ (mem_univ j)
  · exact fun i => le_sup' (fun r => mean y (A r)) (mem_univ i)

theorem exact_pair (A : I → J → ℝ) :
    ∃ x : Mix I, ∃ y : Mix J, fullGap A x y ≤ 0 := by
  classical
  have ne : (stdSimplex ℝ J).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary J)⟩
  obtain ⟨y, hy, x, hx, hu, hl⟩ := GameAlternative.restricted_saddle A (stdSimplex ℝ J) ne
    (convex_stdSimplex ℝ J) (isCompact_stdSimplex ℝ J)
  let v := GameAlternative.pay A y x
  have low (j : J) : v ≤ mean (⟨x,hx⟩ : Mix I) (fun i => A i j) := by
    have claim := hl _ (single_mem_stdSimplex ℝ j)
    rw [GameAlternative.pay_swap A (Pi.single j 1) x] at claim
    simpa [mean, v, GameAlternative.dot_apply, Pi.single_apply, mul_comm] using claim
  have high (i : I) : mean (⟨y,hy⟩ : Mix J) (A i) ≤ v := by
    simpa [mean, v, mul_comm] using hu i
  exact ⟨⟨x,hx⟩, ⟨y,hy⟩, sub_nonpos.mpr <|
    (sup'_le _ _ fun i _ => high i).trans (le_inf' _ _ fun j _ => low j)⟩

def fallback (A : I → J → ℝ) : Mix I × Mix J :=
  (Classical.choose (exact_pair A), Classical.choose (Classical.choose_spec (exact_pair A)))

theorem fallback_gap (A : I → J → ℝ) : fullGap A (fallback A).1 (fallback A).2 ≤ 0 :=
  Classical.choose_spec (Classical.choose_spec (exact_pair A))

/-- The inner solver may itself report failure. Rejection and inner failure
both lead to an exact full-table saddle. -/
def verify (A : I → J → ℝ) (s : ℝ) (cand : Option (Mix I × Mix J)) : State I J :=
  match cand with
  | none => certificate A (fallback A).1 (fallback A).2
  | some c => if fullGap A c.1 c.2 ≤ s then certificate A c.1 c.2
      else certificate A (fallback A).1 (fallback A).2

theorem verify_always_correct (A : I → J → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (cand : Option (Mix I × Mix J)) :
    let b := verify A s cand
    fullGap A b.row b.col ≤ s ∧ |midpoint b - gameValue A| ≤ s/2 := by
  have valid (x : Mix I) (y : Mix J) (h : fullGap A x y ≤ s) :=
    output_guarantee (certificate_sound A x y) (show width (certificate A x y) ≤ s from h)
  have backup := valid _ _ ((fallback_gap A).trans hs)
  cases cand with
  | none => exact backup
  | some c =>
    simp only [verify]
    split
    next h => exact valid _ _ h
    next => exact backup

/-- Stability of the exact gap test under empirical approximation of
each pure opponent's payoff. Thus the post-check accepts an accurate pair. -/
theorem empirical_accept (A : I → J → ℝ) (s : ℝ) (x x' : Mix I) (y y' : Mix J)
    (inner : fullGap A x y ≤ s/2)
    (rows : ∀ j, |mean x' (fun i => A i j) - mean x (fun i => A i j)| ≤ s/4)
    (cols : ∀ i, |mean y' (A i) - mean y (A i)| ≤ s/4) :
    fullGap A x' y' ≤ s := by
  have hlow : lo A x - s/4 ≤ lo A x' := le_inf' _ _ (fun j _ => by
    have := (abs_le.mp (rows j)).1
    have hj : lo A x ≤ mean x (fun i => A i j) := inf'_le _ (mem_univ j)
    linarith)
  have hhigh : hi A y' ≤ hi A y + s/4 := sup'_le _ _ (fun i _ => by
    have := (abs_le.mp (cols i)).2
    have hi' : mean y (A i) ≤ hi A y := le_sup' (fun r => mean y (A r)) (mem_univ i)
    linarith)
  change hi A y - lo A x ≤ s/2 at inner
  change hi A y' - lo A x' ≤ s
  linarith

/-- Exact checks depend only on entries on those rows or columns that carry
positive output mass, so reading entire supporting lines is sufficient. -/
theorem observed_lines_suffice (A A' : I → J → ℝ) (x : Mix I) (y : Mix J)
    (rows : ∀ i, 0 < x.val i → ∀ j, A i j = A' i j)
    (cols : ∀ j, 0 < y.val j → ∀ i, A i j = A' i j) :
    lo A x = lo A' x ∧ hi A y = hi A' y := by
  have row (j : J) : mean x (fun i => A i j) = mean x (fun i => A' i j) := by
    apply sum_congr rfl
    intro i _
    rcases (x.property.1 i).eq_or_lt with h | h
    · simp [← h]
    · exact congrArg (fun z => x.val i * z) (rows i h j)
  have col (i : I) : mean y (A i) = mean y (A' i) := by
    apply sum_congr rfl
    intro j _
    rcases (y.property.1 j).eq_or_lt with h | h
    · simp [← h]
    · rw [cols j h i]
  simp only [lo, hi, row, col]
  simp

#print axioms verify_always_correct
#print axioms empirical_accept
#print axioms observed_lines_suffice

end
end Paper01.Upper.ZeroError
