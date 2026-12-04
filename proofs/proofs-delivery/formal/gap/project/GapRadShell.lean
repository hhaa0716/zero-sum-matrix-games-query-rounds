import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A finite partition is encoded by the map assigning each coordinate its block. -/

namespace Paper01.GapRadShell

open Finset
open scoped BigOperators

variable {J H : Type*} [Fintype J] [Fintype H] [DecidableEq H]

/-- The absolute value of the pairing is bounded by the sum of the blockwise
ℓ¹–ℓ∞ bounds. Empty fibers contribute zero to the pairing. -/
theorem abs_pair_le (block : J → H) (z w : J → ℝ) (b m : H → ℝ)
    (hm : ∀ h, 0 ≤ m h)
    (hz : ∀ h, (∑ j : J with block j = h, |z j|) ≤ b h)
    (hw : ∀ j, |w j| ≤ m (block j)) :
    |∑ j, z j * w j| ≤ ∑ h, b h * m h := by
  calc
    |∑ j, z j * w j| ≤ ∑ j, |z j * w j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |z j| * m (block j) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
    _ = ∑ h, (∑ j : J with block j = h, |z j|) * m h := by
      rw [← sum_fiberwise univ block (fun j ↦ |z j| * m (block j))]
      refine sum_congr rfl fun h _ ↦ ?_
      rw [sum_mul]
      exact sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]
    _ ≤ ∑ h, b h * m h := sum_le_sum fun h _ ↦
      mul_le_mul_of_nonneg_right (hz h) (hm h)

variable {Ω : Type*} [Fintype Ω]

omit [DecidableEq H] in
/-- Exchange the nonnegative shell sum and a finite weighted expectation.
Probability weights are a special case; normalization is unnecessary. -/
theorem mean_le_of_shell (p F : Ω → ℝ) (b B : H → ℝ) (m : Ω → H → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hb : ∀ h, 0 ≤ b h)
    (hF : ∀ u, F u ≤ ∑ h, b h * m u h)
    (hB : ∀ h, (∑ u, p u * m u h) ≤ B h) :
    (∑ u, p u * F u) ≤ ∑ h, b h * B h := by
  calc
    (∑ u, p u * F u) ≤ ∑ u, p u * (∑ h, b h * m u h) :=
      sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hF u) (hp u)
    _ = ∑ h, b h * (∑ u, p u * m u h) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun h _ ↦ sum_congr rfl fun u _ ↦ mul_left_comm _ _ _
    _ ≤ ∑ h, b h * B h := sum_le_sum fun h _ ↦
      mul_le_mul_of_nonneg_left (hB h) (hb h)

/-- The tested vector may itself be chosen as a function of the tape. -/
theorem adaptive_abs_mean_le (block : J → H) (p : Ω → ℝ) (z w : Ω → J → ℝ)
    (b B : H → ℝ) (m : Ω → H → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hm : ∀ u h, 0 ≤ m u h)
    (hz : ∀ u h, (∑ j : J with block j = h, |z u j|) ≤ b h)
    (hw : ∀ u j, |w u j| ≤ m u (block j))
    (hb : ∀ h, 0 ≤ b h) (hB : ∀ h, (∑ u, p u * m u h) ≤ B h) :
    (∑ u, p u * |∑ j, z u j * w u j|) ≤ ∑ h, b h * B h :=
  mean_le_of_shell p _ b B m hp hb
    (fun u ↦ abs_pair_le block (z u) (w u) b (m u) (hm u) (hz u) (hw u)) hB

/-- The weighted expected supremum of a nonempty class is controlled even if
the family of test vectors is infinite and no maximizing vector is given. -/
theorem sup_abs_mean_le {K : Type*} [Nonempty K] (block : J → H)
    (p : Ω → ℝ) (z : K → J → ℝ) (w : Ω → J → ℝ)
    (b B : H → ℝ) (m : Ω → H → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hm : ∀ u h, 0 ≤ m u h)
    (hz : ∀ k h, (∑ j : J with block j = h, |z k j|) ≤ b h)
    (hw : ∀ u j, |w u j| ≤ m u (block j))
    (hb : ∀ h, 0 ≤ b h) (hB : ∀ h, (∑ u, p u * m u h) ≤ B h) :
    (∑ u, p u * (⨆ k, |∑ j, z k j * w u j|)) ≤ ∑ h, b h * B h := by
  apply mean_le_of_shell p _ b B m hp hb _ hB
  intro u
  exact ciSup_le fun k ↦ abs_pair_le block (z k) (w u) b (m u) (hm u) (hz k) (hw u)

private noncomputable def pick {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) : I :=
  Classical.choose (univ.exists_max_image f univ_nonempty)

private theorem le_pick {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (i : I) :
    f i ≤ f (pick f) := (Classical.choose_spec (univ.exists_max_image f univ_nonempty)).2 i (mem_univ i)

/-- A bound on every tape-dependent coordinate selected in a nonempty block
suffices for the linear-class supremum. An empty block needs just `0 ≤ B h`. -/
theorem sup_abs_mean_le_of_selectors {K : Type*} [Nonempty K] (block : J → H)
    (p : Ω → ℝ) (z : K → J → ℝ) (w : Ω → J → ℝ)
    (b B : H → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hz : ∀ k h, (∑ j : J with block j = h, |z k j|) ≤ b h)
    (hb : ∀ h, 0 ≤ b h) (hB₀ : ∀ h, 0 ≤ B h)
    (hsel : ∀ (h : H) [Nonempty {j // block j = h}]
        (q : Ω → {j // block j = h}), (∑ u, p u * |w u (q u)|) ≤ B h) :
    (∑ u, p u * (⨆ k, |∑ j, z k j * w u j|)) ≤ ∑ h, b h * B h := by
  classical
  let m (u : Ω) (h : H) : ℝ :=
    if he : Nonempty {j // block j = h} then
      |w u (pick (I := {j // block j = h}) (fun j ↦ |w u j|))| else 0
  refine sup_abs_mean_le block p z w b B m hp ?_ hz ?_ hb ?_
  · intro u h
    dsimp only [m]
    split <;> first | exact abs_nonneg _ | rfl
  · intro u j
    have h : Nonempty {i // block i = block j} := ⟨⟨j, rfl⟩⟩
    dsimp only [m]
    rw [dif_pos h]
    exact le_pick (fun i : {i // block i = block j} ↦ |w u i|) ⟨j, rfl⟩
  · intro h
    by_cases he : Nonempty {j // block j = h}
    · simpa only [m, dif_pos he] using
        hsel h (fun u ↦ pick (I := {j // block j = h}) (fun j ↦ |w u j|))
    · simpa only [m, dif_neg he, mul_zero, sum_const_zero] using hB₀ h

end Paper01.GapRadShell
