import R5Mask

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}

def leaked (p d : ℝ) (k : ℕ) (V : Mask n) (x : Hist n) :=
  flag (limit p d k < maskCount V (addresses x))

theorem zone_step (hp : 0 < p) (hu : p ≤ 1) (hd : 0 < d)
    (P Q V : Mask n) (i : Fin n)
    (e : ∀ c, P c → Q c) (g : ∀ c, Q c → ¬P c → V c) (v : ∀ c, V c → c.1=i)
    (ask : RuleB n) (t k : ℕ) :
    (law p Q).E (fun A => leaked p d (k+1) V (history ask (t+1) A)) ≤
    (law p Q).E (fun A => leaked p d k V (history ask t A)) +
    (law p P).E (fun A => d⁻¹ * (count i (added ask t (history ask t A)) : ℝ)) := by
  let step := fun x : Hist n => flag (maskCount V (addresses x) ≤ limit p d k ∧
    ⌈d * p⁻¹ ^ limit p d k⌉₊ < count i (added ask t x))
  apply le_trans (b:=(law p Q).E (fun A => leaked p d k V (history ask t A) + step (history ask t A)))
  · apply Law.mono
    intro A
    let x := history ask t A
    have bound : maskCount V (addresses (history ask (t+1) A)) ≤
        maskCount V (addresses x) + count i (added ask t x) := by
      change maskCount V (addresses (extendH x (ask t x) A)) ≤ _
      unfold maskCount count
      rw [(split_batch ask t x A).1,filter_union]
      apply le_trans (card_union_le _ _)
      exact Nat.add_le_add_left (card_le_card (show ((added ask t x).filter V) ⊆ _ from by
        intro c hc; exact mem_filter.mpr ⟨(mem_filter.mp hc).1,v c (mem_filter.mp hc).2⟩)) _
    unfold step leaked
    rw [limit]
    by_cases h : limit p d k < maskCount V (addresses (history ask t A))
    · rw [flag_yes h]
      unfold flag
      split_ifs <;> norm_num
    by_cases a : ⌈d * p⁻¹ ^ limit p d k⌉₊ < count i (added ask t (history ask t A))
    · rw [flag_yes (And.intro (le_of_not_gt h) a),flag_no h]
      unfold flag; split <;> norm_num
    rw [flag_no (not_lt.mpr (bound.trans (Nat.add_le_add (le_of_not_gt h) (le_of_not_gt a))))]
    unfold flag; split_ifs <;> norm_num
  rw [Law.add,weight_E hp hu P Q e ask t step]
  refine add_le_add le_rfl (Law.mono _ (fun A => ?_))
  unfold step flag
  split
  next h =>
    rw [mul_one]
    apply le_trans (weight_le hp hu P Q V g _ A)
    apply le_trans (pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hu) h.1)
    rw [←div_eq_inv_mul,le_div_iff₀ hd,mul_comm]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h.2.le)
  rw [mul_zero]
  positivity

theorem zone (hp : 0 < p) (hu : p ≤ 1) (hd : 0 < d)
    (P Q V : Mask n) (i : Fin n)
    (e : ∀ c, P c → Q c) (g : ∀ c, Q c → ¬P c → V c) (v : ∀ c, V c → c.1=i)
    (ask : RuleB n) (t k : ℕ) :
    (law p Q).E (fun A => leaked p d k V (history ask (t+k) A)) ≤
    (law p P).E (fun A => flag (touch V (history ask t A))) +
    (law p P).E (fun A => d⁻¹ * (count i (addresses (history ask (t+k) A)) : ℝ)) := by
  induction k with
  | zero =>
    have id (x) : leaked p d 0 V x = flag (touch V x) := by
      unfold leaked limit maskCount touch
      simp only [card_pos,Finset.Nonempty,mem_filter]
    simp only [Nat.add_zero,id]
    rw [hit_eq hp hu P Q V e g ask t]
    exact le_add_of_nonneg_right (show 0 ≤ (law p P).E _ from
      (Law.const _ 0).symm.le.trans (Law.mono _ (fun _ => by positivity)))
  | succ k ih =>
    rw [←Nat.add_assoc]
    apply le_trans (zone_step hp hu hd P Q V i e g v ask (t+k) k)
    apply le_trans (add_le_add ih le_rfl)
    rw [add_assoc,←Law.add]
    refine add_le_add le_rfl (Law.mono _ (fun A => ?_))
    rw [next_count,Nat.cast_add,mul_add]

#print axioms zone_step
#print axioms zone
end
end RoundBudget

