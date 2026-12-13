import S4Base

/-! Assemble the local decisions without revealing anything but the old
observation. The same observation selects the same deterministic subplan
even if its conditional mass vanishes. -/
namespace Thin
open Finset Batch2 BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J M B : ℕ} [NeZero n] {s : ℝ} {P : Param n M s}

theorem Block.fuse (H : Block P B) (hJ : 0 < J) {t m : ℕ} (ht : t+m ≤ M) (hm : m ≤ B)
    {p : Grid n J → ℝ} (hp : Prob p) (x : Grid n J → Match P)
    (rx : ∀ a, Reach P (board a) t (x a)) :
    ∃ (q : Requests n J) (y : Grid n J → Match P),
      (∀ a, Reach P (board a) (t+m) (y a)) ∧
      (∀ i < 3, ∀ a b, see P (x a) = see P (x b) →
        agree q a b i → q a i = q b i) ∧
      (∀ a b, see P (x a) = see P (x b) →
        agree q a b 3 → see P (y a) = see P (y b)) ∧
      (∀ a, credit P (board a) (t+m) (y a) < 1 →
        credit P (board a) t (x a) < 1 ∧
        (paid q a 3:ℝ) ≤ (y a).cost - ((x a).cost:ℝ) + 3*((m:ℝ)/M)*charge P) ∧
      E p (fun a => min 1 (credit P (board a) (t+m) (y a))) ≤
        E p (fun a => min 1 (credit P (board a) t (x a))) + (m:ℝ)/(32*M) := by
  let h := fun a => see P (x a)
  let w := fun v a => if h a = v then p a else 0
  have localPlan (v : ShowGame n) := H J hJ t m ht hm x v (w v) rx
    (fun a => ite_nonneg (hp.1 a) le_rfl)
    (fun a ha => by by_contra e; exact ha (if_neg e))
  choose q y spec using localPlan
  let Q := fun a => q (h a) a
  let Y := fun a => y (h a) a
  refine ⟨Q,Y,fun a => (spec (h a)).1 a rfl,?_,?_,
    fun a => (spec (h a)).2.2.2.1 a rfl,?_⟩
  · intro i hi a b e eq
    change h a = h b at e
    change q (h a) a i = q (h b) b i
    rw [←e]
    exact (spec (h a)).2.1 i hi a b rfl e.symm eq
  · intro a b e eq
    change h a = h b at e
    change see P (y (h a) a) = see P (y (h b) b)
    rw [←e]
    exact (spec (h a)).2.2.1 a b rfl e.symm eq
  · let W := univ.image h
    have mem (a) : h a ∈ W := mem_image_of_mem _ (mem_univ _)
    have mass : ∑ v ∈ W, ∑ a, w v a = 1 := by
      rw [sum_comm,← hp.2]
      apply sum_congr rfl
      intro a _
      simp only [w,sum_ite_eq,mem,if_true]
    have total := sum_le_sum (s:=W) (fun v _ => (spec v).2.2.2.2)
    rw [← sum_mul,mass,one_mul,sum_comm] at total
    rw [← sub_le_iff_le_add',← E_sub]
    apply le_trans _ total
    apply le_of_eq
    apply sum_congr rfl
    intro a _
    simp only [w,ite_mul,zero_mul,sum_ite_eq,mem,if_true]
    rfl

#print axioms Block.fuse
end
end Thin
