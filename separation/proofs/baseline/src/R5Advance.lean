import R5Average
import R5Zone

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
variable [NeZero n] [NeZero z]
variable (C : Fin n → Fin r → Fin z) (ask : RuleB n)

omit [NeZero n] [NeZero z] in
theorem digit_count (U : Finset (Cell n)) (V : Mask n) (f : Cell n → Fin z) (E : Fin z → Prop)
    (h : ∀ a, E a → ∃ c ∈ U, V c ∧ f c = a) :
    ∑ a, flag (E a) ≤ (maskCount V U : ℝ) := by
  let T := U.filter V
  have e : univ.filter E ⊆ T.image f := by
    intro a ha
    obtain ⟨c,hc,b,d⟩ := h a (mem_filter.mp ha).2
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,b⟩,d⟩
  unfold flag
  rw [←sum_filter]
  simpa [maskCount,T] using Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card e).trans card_image_le)

def risk (p : ℝ) (t : ℕ) (j : Fin r) := avg (fun I W =>
  (law p (past C I W j.val)).E (fun A => flag (touch (zoneAt C I W j) (history ask t A))))

def exposure (p : ℝ) (t : ℕ) (j : Fin r) := avg (fun I W =>
  (law p (fake C I W j)).E (fun A => flag (touch (hidden C I W j) (history ask t A))))

def useCost (p : ℝ) (P : (Fin r → Fin n) → (Fin r → Fin z) → Mask n) (t : ℕ) :=
  (family p P).E (fun A => (Reads ask t A : ℝ))

theorem pay_next (p : ℝ) (t : ℕ) (j l : Fin r) (hj : l.val=j.val+1) :
    avg (fun I W => (law p (fake C I W j)).E (fun A =>
      flag (touch (zoneAt C I W l) (history ask t A)))) ≤
    (z:ℝ)⁻¹ * ((n:ℝ)⁻¹ * useCost ask p (fun I W => fake C I W j) t) := by
  let B := fun I W => (law p (fake C I W j)).E (fun A =>
    (count (I l) (addresses (history ask t A)) : ℝ))
  apply le_trans (b:=(z:ℝ)⁻¹ * avg B)
  · rw [←avg_mul]
    apply avg_digit j
    intro I W
    simp only [fake_digit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [←Law.sumE _ (fun a A => flag (touch (zoneAt C I (Function.update W j a) l) (history ask t A)))]
    apply Law.mono
    intro A
    have id (U : Finset (Cell n)) : count (I l) U = maskCount (fun c => c.1=I l) U := by
      unfold count maskCount
      congr 1
      ext c; simp
    rw [id]
    apply digit_count (addresses (history ask t A)) (fun c => c.1=I l) (fun c => C c.2 j)
      (fun a => touch (zoneAt C I (Function.update W j a) l) (history ask t A))
    intro a h
    obtain ⟨c,hc,e⟩ := h
    exact ⟨c,hc,next_digit C I W j l hj a c e⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold useCost
  rw [family_E,←avg_mul]
  apply avg_row l
  intro I W
  simp only [B,fake_row C I W j l (by omega),Function.update_self]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [←Law.sumE _ (fun i A => (count i (addresses (history ask t A)):ℝ))]
  simp only [←Nat.cast_sum,count_sum,Reads,le_refl]

theorem advance (hp : 0<p) (hu : p≤1) (t : ℕ) (j l : Fin r) (hj : l.val=j.val+1) :
    risk C ask p t l ≤ exposure C ask p t j +
      (z:ℝ)⁻¹ * ((n:ℝ)⁻¹ * useCost ask p (fun I W => fake C I W j) t) := by
  rw [add_comm]
  apply le_trans _ (add_le_add (pay_next C ask p t j l hj) le_rfl)
  unfold exposure risk
  rw [←avg_add]
  apply avg_le
  intro I W
  rw [hj]
  exact switch hp hu _ _ _ (past_le C I W j) (diff_fake C I W j) ask t (touch (zoneAt C I W l))

#print axioms pay_next
#print axioms advance
end
end RoundBudget

