import M5Staircase

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}


open Edge2.Coarse.Stair (level logN depthOK)
open Complexity (Between optimum Exact Family)
open Review.Stair (Upper)

/-- One pair of rates simultaneously for all models between a finite
path certificate and arbitrary eventually stable algorithms. The batch
cap r, both coefficients and the dimension cutoff depend only on s. -/
def stairCosts (s : ℝ) (L j : ℕ) :=
  ∃ (r : ℕ) (c C : ℝ), 0<c ∧ 0<C ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass),
      Exact n D s r (C*n*logN j n) ∧
      ∀ P : Family, Between P → ∀ t : Task, (t=.gap ∨ t=.both) →
         c*n*logN (L+1) n ≤ optimum P n D t s ∧ optimum P n D t s ≤ C*n*logN j n

theorem stair_merge {j : ℕ} (hl : 0<L) (hs : 0<s) (he : s < 1-1/((L:ℝ)+1))
    (hi : Upper s j) : stairCosts s L j := by
  obtain ⟨c,hc,low⟩ := Edge2.Coarse.Stair.lower.{0} L hl s hs he
  obtain ⟨r,C,hC,high⟩ := hi
  refine ⟨r,c,C,hc,hC,?_⟩
  filter_upwards [low,high] with n lo up
  intro nz D
  refine ⟨up D,?_⟩
  intro P between t ht
  have b (Q : ℝ) (alg : Complexity.Admissible n D t s Q) : c*n*logN (L+1) n ≤ Q := by
    obtain ⟨Ω,m,μ,p,a⟩ := Complexity.toColumn alg ht
    let := m
    let := p
    exact lo s le_rfl μ a
  exact ⟨Complexity.opt_lower between hs b,Complexity.opt_upper between ⟨_,b⟩ ((up D).forget ht)⟩

/-- The open interval and boundary stated with the actual floor formula.
The last clause includes the stronger boundary converse (Proposition 15). -/
theorem theorem14_complete (hs : 0<s) (hs' : s<1) :
    let L := level s
    0<L ∧ 1-1/(L:ℝ) ≤ s ∧ s < 1-1/((L:ℝ)+1) ∧
    (1-1/(L:ℝ)<s → stairCosts s L (L+1)) ∧
    (s=1-1/(L:ℝ) → 2≤L ∧ stairCosts s L L ∧
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Family, Between P →
        ∀ D (t : Task), (t=.gap ∨ t=.both) →
        c*n*√(logN L n/logN (L+1) n) ≤ optimum P n D t s) := by
  let L := level s
  obtain ⟨hl,he⟩ := depthOK s hs hs'
  have lp : 0<(L:ℝ) := Nat.cast_pos.mpr hl
  have v : (L:ℝ) ≤ 1/(1-s) := Nat.floor_le (by have := sub_pos.mpr hs'; positivity)
  have k : 1-1/(L:ℝ) ≤ s := by
    have e : 1-s ≤ 1/(L:ℝ) := (le_div_iff₀ lp).mpr (by
      linarith only [(le_div_iff₀ (sub_pos.mpr hs')).mp v])
    linarith
  refine ⟨hl,k,he,fun h => stair_merge hl hs he (Review.Stair.theorem14 hl h),?_⟩
  intro eq
  have h2 : 2 ≤ L := by
    by_contra! u
    have a : L = 1 := by change 0<L at hl;omega
    change s=1-1/(L:ℝ) at eq
    rw [a,Nat.cast_one,div_one,sub_self] at eq
    exact hs.ne' eq
  have u : Upper s L := by
    have b := Review.Stair.theorem14_boundary h2
    rw [show s=1-1/(L:ℝ) from eq]
    exact b
  refine ⟨h2,stair_merge hl hs he u,?_⟩
  obtain ⟨c,hc,g⟩ := Edge2.Coarse.Stair.Boundary.critical L h2
  refine ⟨c,hc,?_⟩
  filter_upwards [g] with n b
  intro P bet D t ht
  exact (b P bet D t ht).trans_eq (congrArg (optimum P n D t) eq.symm)

#print axioms stair_merge
#print axioms theorem14_complete

end
end RoundBudget

