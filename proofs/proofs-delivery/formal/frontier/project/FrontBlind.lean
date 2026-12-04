import FrontMass
import DenseTransfer
import Mathlib.Tactic

/-! Queries on two complete families of lines and on their supplementary
rectangle control bilinear payoffs by two products of outside masses. -/
namespace Paper01.FrontBlind
open Finset
open Paper01.Upper.DenseTransfer
open scoped Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def visible (Sr : Set I) (Sc : Set J) (Lr : Set I) (Lc : Set J) (i : I) (j : J) : Prop :=
  i ∈ Sr ∨ j ∈ Sc ∨ (i ∈ Lr ∧ j ∈ Lc)

def pay (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  dot x (fun i => dot y (A i))

private def mask {T : Type*} (S : Set T) (i : T) : ℝ := if i ∈ S then 0 else 1

private theorem mask_nonneg {T : Type*} (S : Set T) (i : T) : 0 ≤ mask S i := by
  unfold mask
  split <;> norm_num

private theorem mask_mass {T : Type*} [Fintype T] (w : T → ℝ) (S : Set T) :
    dot w (mask S) = FrontCover.outside w S := by
  classical
  unfold dot FrontCover.outside
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [mask,hi]

private theorem rank_one (x : I → ℝ) (y : J → ℝ) (f : I → ℝ) (g : J → ℝ) :
    pay (fun i j => f i * g j) x y = dot x f * dot y g := by
  unfold pay dot
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pay_add (x : I → ℝ) (y : J → ℝ) (A B : I → J → ℝ) :
    pay (fun i j => A i j + B i j) x y = pay A x y + pay B x y := by
  unfold pay dot
  simp only [mul_add, Finset.sum_add_distrib]

theorem pay_le {A M : I → J → ℝ} {x : I → ℝ} {y : J → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (Sr : Set I) (Sc : Set J) (Lr : Set I) (Lc : Set J)
    (rangeDiff : ∀ i j, A i j - M i j ≤ 1)
    (agree : ∀ i j, visible Sr Sc Lr Lc i j → A i j = M i j) :
    pay A x y ≤ pay M x y + FrontCover.outside x Sr * FrontCover.outside y Lc +
      FrontCover.outside x Lr * FrontCover.outside y Sc := by
  classical
  let P (i : I) (j : J) := mask Sr i * mask Lc j
  let Q (i : I) (j : J) := mask Lr i * mask Sc j
  have hpoint (i : I) (j : J) : A i j ≤ M i j + P i j + Q i j := by
    by_cases hvis : visible Sr Sc Lr Lc i j
    · rw [agree i j hvis]
      have hP := mul_nonneg (mask_nonneg Sr i) (mask_nonneg Lc j)
      have hQ := mul_nonneg (mask_nonneg Lr i) (mask_nonneg Sc j)
      change M i j ≤ M i j + mask Sr i * mask Lc j + mask Lr i * mask Sc j
      linarith
    · have ns : i ∉ Sr := fun h => hvis (Or.inl h)
      have nt : j ∉ Sc := fun h => hvis (Or.inr (Or.inl h))
      by_cases hlr : i ∈ Lr <;> by_cases hlc : j ∈ Lc
      · exact (hvis (Or.inr (Or.inr ⟨hlr,hlc⟩))).elim
      all_goals
        simp [P,Q,mask,ns,nt,hlr,hlc]
        linarith [rangeDiff i j]
  calc
    pay A x y ≤ pay (fun i j => M i j + P i j + Q i j) x y :=
      dot_mono hx fun i => dot_mono hy (hpoint i)
    _ = pay M x y + pay P x y + pay Q x y := by
      rw [pay_add x y (fun i j => M i j + P i j) Q,pay_add]
    _ = _ := by simp only [P,Q,rank_one,mask_mass]

/-- Arbitrary bounded completions agreeing on the queried cells differ
in expected payoff by at most a sum of two products of outside masses. -/
theorem payoff_error {A M : I → J → ℝ} {x : I → ℝ} {y : J → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (Sr : Set I) (Sc : Set J) (Lr : Set I) (Lc : Set J)
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hM : ∀ i j, M i j ∈ Set.Icc 0 1)
    (agree : ∀ i j, visible Sr Sc Lr Lc i j → A i j = M i j) :
    |pay A x y - pay M x y| ≤
      FrontCover.outside x Sr * FrontCover.outside y Lc +
      FrontCover.outside x Lr * FrontCover.outside y Sc := by
  have upper := pay_le hx hy Sr Sc Lr Lc (fun i j => sub_le_self _ (hM i j).1 |>.trans (hA i j).2) agree
  have lower := pay_le hx hy Sr Sc Lr Lc (fun i j => sub_le_self _ (hA i j).1 |>.trans (hM i j).2)
    (fun i j h => (agree i j h).symm)
  apply abs_le.mpr
  constructor <;> linarith

end
end Paper01.FrontBlind
