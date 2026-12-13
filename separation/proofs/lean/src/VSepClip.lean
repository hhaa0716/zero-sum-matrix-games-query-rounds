import J5Finite

namespace Matched.Center
open Finset Real Posterior
open scoped Classical
noncomputable section

variable {n l : ℕ} {θ s r : ℝ}

/-- Conditional probability after clipping only the marked columns. -/
def clipped (θ s : ℝ) (u : Row n) (a : Marks n) (c : Cell n) : ℝ :=
  (1 + if a c.2 then min (u c.1) (-8*s) else F θ * u c.1)/2

theorem clipBounds (H : Scale θ r) (u : Row n) (a : Marks n)
    (hu : ∀ i, |u i| ≤ r) (hr : 16*s ≤ r) (hs : 0<s) (c : Cell n) :
    (1/4 ≤ probBit θ u a c ∧ probBit θ u a c ≤ 3/4) ∧
    (1/4 ≤ clipped θ s u a c ∧ clipped θ s u a c ≤ 3/4) ∧
    (probBit θ u a c-clipped θ s u a c)^2 =
      (max (u c.1 + 8*s) 0)^2 / 4 * flag (a c.2=true) := by
  obtain ⟨lo,hi⟩ := abs_le.mp (hu c.1)
  have small := H.short
  by_cases y : a c.2 = true
  · simp only [probBit,clipped,flag,y,if_true,mul_one]
    refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
    · have h : -r ≤ min (u c.1) (-8*s) := le_min lo (by linarith)
      constructor <;> linarith [min_le_left (u c.1) (-8*s)]
    · rcases le_total (u c.1) (-8*s) with h|h
      · rw [min_eq_left h,max_eq_right (by linarith : u c.1 + 8*s ≤ 0)]
        ring
      rw [min_eq_right h,max_eq_left (by linarith : 0 ≤ u c.1 + 8*s)]
      ring
  · obtain ⟨fl,fh⟩ := F_bound H.pos H.small
    have hf : |F θ| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have bound : |F θ*u c.1| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans (hu _)
    obtain ⟨b0,b1⟩ := abs_le.mp bound
    simp only [probBit,clipped,flag,if_neg y,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,True.intro⟩

theorem clipFixed [NeZero n] (H : Scale θ r) (u : Row n) (a : Marks n)
    (hu : ∀ i, |u i| ≤ r) (hr : 16*s ≤ r)
    (hl : 0 < l) (hs : 0 < s) (hscale : 96 ≤ (l:ℝ)*s^2) :
    (Law.joint (fun c => coin (clipped θ s u a c))).E
        (fun A => flag (1/2-3*s < value A)) ≤
      ((n+l-1).choose l:ℝ) * ∏ i, tilt (1/4) (a i) := by
  have ht (i j : Fin n) := (clipBounds H u a hu hr hs (j,i)).2.1
  refine net (Equiv.prodComm _ _) flip _ (fun i j => 1-clipped θ s u a (j,i))
    ?_ (fun i => a i) ?_ ?_ hl hs hscale _ weak
  · intro i j b
    have h : 0 ≤ clipped θ s u a (j,i) := by linarith [(ht i j).1]
    have p : clipped θ s u a (j,i) ≤ 1 := by linarith [(ht i j).2]
    change (coin (clipped θ s u a (j,i))).wt b = Edge2.atom _ (!b)
    cases b <;> simp [coin,Edge2.atom,min_eq_right p,max_eq_right h]
  · intro i j
    constructor <;> linarith [(ht i j).1,(ht i j).2]
  · intro i h j
    refine ⟨Or.inr (Or.inr ?_),?_⟩
    · constructor
      · simp only [clipped,h,if_true]
        linarith [min_le_right (u j) (-8*s)]
      · linarith [(ht i j).1]
    · simp only [clipped,h,if_true]
      linarith [min_le_right (u j) (-8*s)]

#print axioms clipFixed
end
end Matched.Center
