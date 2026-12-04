import GapRadLayerFit
import GapRadUniform
import GapRadLinear
import GapRadDeviation

/-! Local empirical representation from one actual iid pool, uniformly over
all dominated subdistributions, in the payoff seminorm of a possibly
infinite local opponent set. Shell sizes affect only the square-root logs. -/
namespace Paper01.GapRad
open Finset
open scoped Classical

variable {L H J V : Type*} [Fintype L] [Fintype H] [DecidableEq H]
  [Fintype J] [Nonempty J]

noncomputable def signBudget (block : L → H) (b : H → ℝ) (k : ℕ) : ℝ :=
  (∑ h, b h * Real.sqrt (2 * (k : ℝ) * Real.log (2 * (Fintype.card {l // block l = h} : ℝ)))) +
    Real.sqrt (2 * (k : ℝ) * Real.log 2)

/-- Population-minus-empirical hinge deviation, with the full continuum
of intercepts and shell-constrained signed test vectors. -/
theorem uniform_shell_tail (block : L → H) (b : H → ℝ) (hb : ∀ h, 0 ≤ b h)
    (A : L → J → ℝ) (hA : ∀ l j, |A l j| ≤ 1) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) (k : ℕ) (hk : 0 < k) (u : ℝ) (hu : 0 ≤ u) :
    (∑ z ∈ univ.filter (fun z : Fin k → J => ∃ t : ShellTest block b,
       2 * signBudget block b k / k + u <
       (∑ j, p j * hingeCost A t j) - (∑ l, hingeCost A t (z l)) / k), ∏ l, p (z l)) ≤
      Real.exp (-(2 * (k : ℝ) * u^2) / (2 : ℝ)^2) := by
  classical
  let _ := shellTest_nonempty block b hb
  apply uniform_finite_witness
  intro g
  let score (j : J) (i : Fin k → J) := hingeCost A (g i) j
  have osc (i : Fin k → J) (j j' : J) : score j i - score j' i ≤ 2 := by
    have hhi := (hingeCost_range A hA (g i) j).2
    have hlo := (hingeCost_range A hA (g i) j').1
    dsimp only [score]
    linarith only [hhi, hlo]
  have rad (s : Fin k → J) : GapRadSign.meanMax (List.ofFn (fun l => score (s l))) 0 ≤
      signBudget block b k :=
    GapRadLinear.hinge_shell block (fun i => (g i).z) (fun i => (g i).u)
      (fun l j => A j (s l)) b hb (fun i => (g i).shell) (fun i => (g i).intercept)
      (fun l j => hA j (s l))
  exact GapRadDeviation.finite_tail p hp h1 score k hk 2 (by norm_num) osc
    (signBudget block b k) rad u hu

/-- The probability that a pool fails to represent *some* possibly
sample-dependent dominated mass, uniformly against all opponents, is
at most the Hoeffding tail in this formula. -/
theorem local_cover (block : L → H) (b : H → ℝ) (hb : ∀ h, 0 ≤ b h)
    (A : L → J → ℝ) (hA : ∀ l j, |A l j| ≤ 1)
    (Y : V → L → ℝ) (hY : ∀ v l, 0 ≤ Y v l) (hYm : ∀ v, (∑ l, Y v l) ≤ 1)
    (hYs : ∀ v h, (∑ l : L with block l = h, Y v l) ≤ b h)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (D : ℝ) (hD : 0 ≤ D) (k : ℕ) (hk : 0 < k) (u : ℝ) (hu : 0 ≤ u) :
    let ρ := 2 * signBudget block b k / k + u
    (∑ z ∈ univ.filter (fun z : Fin k → J =>
      ¬ Fits (fun v j => ∑ l, Y v l * A l j) (fun j => D * p j) (D * ρ) z),
        ∏ l, p (z l)) ≤ Real.exp (-(2 * (k : ℝ) * u^2) / (2 : ℝ)^2) := by
  classical
  intro ρ
  have hC : 0 ≤ signBudget block b k :=
    add_nonneg (sum_nonneg (fun h _ => mul_nonneg (hb h) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  have hρ : 0 ≤ ρ := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) (Nat.cast_nonneg _)) hu
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  apply le_trans _ (uniform_shell_tail block b hb A hA p hp h1 k hk u hu)
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => prod_nonneg fun l _ => hp (z l))
  intro z hz
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  by_contra! ok
  apply (mem_filter.mp hz).2
  apply fits_of_shell_event block b hb A hA Y hY hYm hYs p z D ρ hD hρ
  intro t
  rw [Fintype.card_fin]
  linarith only [ok t]

#print axioms local_cover
end Paper01.GapRad
