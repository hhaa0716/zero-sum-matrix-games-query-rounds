import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! Appendix J.2: choosing an outer tail pair *after* observing estimated
values is legitimate when one event bounds every entry of the candidate table. -/
namespace RankCheck.J2Select

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  {P Q : Type*}

noncomputable def tableGap (H : I → J → ℝ) (c : I × J) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun d : I × J => H d.1 c.2 - H c.1 d.2)

noncomputable def select (H : I → J → ℝ) : I × J :=
  Classical.choose (Finset.univ.exists_min_image (tableGap H) Finset.univ_nonempty)

theorem select_best (H : I → J → ℝ) (c : I × J) :
    tableGap H (select H) ≤ tableGap H c :=
  (Classical.choose_spec (Finset.univ.exists_min_image (tableGap H) Finset.univ_nonempty)).2 c
    (Finset.mem_univ c)

/-- R and C embed empirical candidates in the true tail domains. The two
cover hypotheses provide uniformly accurate substitutions in the full game
W. The chosen pair itself depends only on the estimated matrix H. -/
theorem uniform_choice (R : I → P) (C : J → Q) (W : P → Q → ℝ) (H : I → J → ℝ)
    (ε θ v : ℝ) (entry : ∀ i j, |H i j - W (R i) (C j)| ≤ ε)
    (rowCover : ∀ p, ∃ i, ∀ q, |W p q - W (R i) q| ≤ θ)
    (colCover : ∀ q, ∃ j, ∀ p, |W p q - W p (C j)| ≤ θ)
    (p₀ : P) (q₀ : Q) (hrow : ∀ q, v ≤ W p₀ q) (hcol : ∀ p, W p q₀ ≤ v)
    (p : P) (q : Q) :
    W p (C (select H).2) - W (R (select H).1) q ≤ 4 * (θ+ε) := by
  obtain ⟨i₀,hi⟩ := rowCover p₀
  obtain ⟨j₀,hj⟩ := colCover q₀
  have candidate : tableGap H (i₀,j₀) ≤ 2*(θ+ε) := by
    apply Finset.sup'_le
    rintro ⟨i,j⟩ _
    change H i j₀ - H i₀ j ≤ _
    linarith [(abs_le.mp (entry i j₀)).2, (abs_le.mp (hj (R i))).1,
      hcol (R i), (abs_le.mp (entry i₀ j)).1, (abs_le.mp (hi (C j))).2,
      hrow (C j)]
  obtain ⟨i, rip⟩ := rowCover p
  obtain ⟨j, cjq⟩ := colCover q
  have deviation : H i (select H).2 - H (select H).1 j ≤ tableGap H (select H) :=
    Finset.le_sup' (s := Finset.univ) (f := fun d : I × J => H d.1 (select H).2 - H (select H).1 d.2)
      (Finset.mem_univ (i,j))
  linarith [(select_best H (i₀,j₀)).trans candidate,
    (abs_le.mp (rip (C (select H).2))).2, (abs_le.mp (cjq (R (select H).1))).1,
    (abs_le.mp (entry i (select H).2)).1, (abs_le.mp (entry (select H).1 j)).2]

#print axioms uniform_choice
end RankCheck.J2Select
