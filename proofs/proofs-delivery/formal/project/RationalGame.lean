import RationalLP
import GameAlternative
import HiddenPathValues

/-! For the rational interface used in §8, every nonempty finite input
board has an exact rational saddle certificate, against arbitrary real
mixed deviations by HiddenPath.real_saddle_of_hasValue. -/
namespace Paper01.Upper.RationalGame
open Finset Paper01.RationalLP Paper01.GameAlternative HiddenPath

private theorem nonneg_retraction {K : Type} [Fintype K] (g : K → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (g i) := by
  classical
  let S := (Finset.univ.image g).filter (0 < ·)
  obtain ⟨f,hf,h⟩ := positive_retraction S (fun _ hx => (mem_filter.mp hx).2)
  refine ⟨f,hf,fun i => ?_⟩
  rcases (hg i).eq_or_lt with hi | hi
  · simp [← hi]
  · exact (h _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),hi⟩)).le

theorem rational_saddle {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℚ) : ∃ v : ℚ, HasValue A v := by
  classical
  let Ar (i : I) (j : J) : ℝ := A i j
  have ne : (stdSimplex ℝ J).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary J)⟩
  obtain ⟨y,hy,x,hx,upper,lower⟩ := restricted_saddle Ar (stdSimplex ℝ J) ne
    (convex_stdSimplex ..) (isCompact_stdSimplex ..)
  let v := pay Ar y x
  let rs (i : I) := v - ∑ j, (A i j : ℝ)*y j
  let cs (j : J) := (∑ i, (A i j : ℝ)*x i) - v
  have hr (i) : 0 ≤ rs i := sub_nonneg.mpr (upper i)
  have hc (j : J) : 0 ≤ cs j := by
    have h := lower _ (single_mem_stdSimplex ℝ j)
    have val : pay Ar (Pi.single j 1) x = ∑ i, (A i j : ℝ)*x i := by
      rw [pay_swap]
      simp [dot_apply, Pi.single_apply, Ar]
    apply sub_nonneg.mpr
    exact h.trans_eq val
  let g : (I ⊕ J) ⊕ (I ⊕ J) → ℝ := Sum.elim (Sum.elim x y) (Sum.elim rs cs)
  have gpos (k) : 0 ≤ g k := by
    rcases k with (i|j)|(i|j)
    · exact hx.1 i
    · exact hy.1 j
    · exact hr i
    · exact hc j
  obtain ⟨f,h1,hpos⟩ := nonneg_retraction g gpos
  have lin (a : ℚ) (r : ℝ) : f ((a : ℝ)*r) = a*f r := by
    simpa only [Rat.smul_def, Rat.cast_id] using f.map_smul a r
  let X : Strategy I := ⟨fun i => f (x i), fun i => hpos (.inl (.inl i)), by rw [← map_sum,hx.2,h1]⟩
  let Y : Strategy J := ⟨fun j => f (y j), fun j => hpos (.inl (.inr j)), by rw [← map_sum,hy.2,h1]⟩
  refine ⟨f v, X,Y,fun j => ?_, fun i => ?_⟩
  · have h := hpos (.inr (.inr j))
    change 0 ≤ f ((∑ i, (A i j : ℝ)*x i)-v) at h
    apply sub_nonneg.mp
    simp only [map_sub,map_sum,lin] at h
    simpa only [HiddenPath.payoff, X, mul_comm] using h
  · have h := hpos (.inr (.inl i))
    change 0 ≤ f (v - ∑ j, (A i j : ℝ)*y j) at h
    apply sub_nonneg.mp
    simp only [map_sub,map_sum,lin] at h
    simpa only [HiddenPath.payoff, Y, mul_comm] using h

#print axioms rational_saddle
end Paper01.Upper.RationalGame

