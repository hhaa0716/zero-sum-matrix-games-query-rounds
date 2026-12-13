import S4Append
import S4Fibre
import S4Start

/-! Induct over blocks of arbitrary lengths, allowing the last one to
be shorter. Both the charge overhead and the drift allowance telescope. -/
namespace Thin
open Finset Batch2 BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J M B : ℕ} [NeZero n] {s : ℝ} {P : Param n M s}

set_option maxHeartbeats 500000 in
theorem Block.many (H : Block P B) (hJ : 0 < J) {p : Grid n J → ℝ} (hp : Prob p)
    (b t : ℕ) (ht : t ≤ M) (cover : t ≤ b*B) :
    ∃ (q : Requests n J) (x : Grid n J → Match P), causal q (3*b) ∧
      (∀ a a', agree q a a' (3*b) → see P (x a) = see P (x a')) ∧
      (∀ a, Reach P (board a) t (x a)) ∧
      (∀ a, credit P (board a) t (x a) < 1 →
        (paid q a (3*b):ℝ) ≤ (x a).cost + 3*((t:ℝ)/M)*charge P) ∧
      E p (fun a => min 1 (credit P (board a) t (x a))) ≤ 3/32 + (t:ℝ)/(32*M) := by
  induction b generalizing t with
  | zero =>
    rw [zero_mul] at cover
    have : t = 0 := by omega
    subst t
    obtain ⟨x,c,r,e⟩ := initial_cheap P p hp
    change x.cost = 0 at c
    simp only [mul_zero,Nat.cast_zero,zero_div,add_zero]
    refine ⟨fun _ _ => ∅,fun _ => x,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ _ => rfl,r,fun _ _ => ?_,(E_mono hp fun _ => min_le_right _ _).trans e⟩
    simp [paid,c]
  | succ b ih =>
    let u := min t (b*B)
    let m := t-u
    have ut : u ≤ t := min_le_left .. 
    have ub : u ≤ b*B := min_le_right ..
    have split : u+m = t := by omega
    have hm : m ≤ B := by
      rw [Nat.succ_mul] at cover
      unfold m u
      omega
    obtain ⟨q,x,ca,obs,r,c,e⟩ := ih u (ut.trans ht) ub
    obtain ⟨v,y,r',step,out,c',e'⟩ := H.fuse hJ (t:=u) (m:=m) (by omega) hm hp x r
    rw [split] at r' c' e'
    rw [Nat.mul_succ]
    have splitR : (u:ℝ)+m=t := by exact_mod_cast split
    refine ⟨splice q v (3*b),y,splice_causal ca
      (fun i hi a a' old => step i hi a a' (obs a a' old)),?_,r',?_,?_⟩
    · intro a a' ha
      exact out a a' (obs _ _ (splice_old ha)) (splice_rest ha)
    · intro a ha
      obtain ⟨s',v'⟩ := c' a ha
      rw [splice_paid,Nat.cast_add,← splitR,add_div]
      linarith only [c a s',v']
    rw [← splitR,add_div]
    linarith only [e,e']

#print axioms Block.many
end
end Thin
