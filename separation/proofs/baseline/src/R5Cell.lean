import R5Twin

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)


variable [NeZero n] [NeZero z]
theorem avg_rev (f : (Fin r → Fin n) → (Fin r → Fin z) → ℝ) :
    avg f = (toss r z).E (fun W => (toss r n).E (fun I => f I W)) := by
  simp only [avg,Law.E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum {α : Type} [Fintype α] (f : α → (Fin r → Fin n) → (Fin r → Fin z) → ℝ) :
    avg (fun I W => ∑ a, f a I W) = ∑ a, avg (f a) := by
  simp only [avg,Law.sumE]

def checkAt (ask : RuleB n) (t : ℕ) (c : Cell n) := c ∈ ask t (pathAt C I W ask t)

variable (ask : RuleB n)

theorem row_ticket (t : ℕ) (c : Cell n) (j : Fin r)
    (l : (Fin r → Fin z) → Fin r) :
    avg (fun I W => flag (checkAt C I W ask t c ∧ C c.2 j = W j ∧
      t ≤ 2*(l W).val ∧ c.1=I (l W))) ≤
    (n:ℝ)⁻¹ * avg (fun I W => flag (checkAt C I W ask t c ∧ C c.2 j = W j)) := by
  rw [←avg_mul,avg_rev,avg_rev]
  apply Law.mono
  intro W
  by_cases h : t ≤ 2*(l W).val
  · rw [toss_E (l W)]
    apply Law.mono
    intro I
    have eq (i) : checkAt C (Function.update I (l W) i) W ask t c ↔ checkAt C I W ask t c := by
      unfold checkAt;rw [path_row C I W ask _ _ h]
    simp only [eq,h,true_and,Function.update_self]
    by_cases e : checkAt C I W ask t c ∧ C c.2 j = W j
    · simp [e.1,e.2,flag]
    by_cases k : checkAt C I W ask t c
    · have x : C c.2 j ≠ W j := fun a => e ⟨k,a⟩
      simp [x]
    simp [k]
  apply Law.mono
  intro I
  simp only [h,false_and,and_false,flag_no (not_false : ¬False)]
  exact mul_nonneg (by positivity) (flag_nn _)

theorem digit_ticket (c : Cell n) (j : Fin r) (ht : t ≤ 2*j.val+1) :
    avg (fun I W => flag (checkAt C I W ask t c ∧ C c.2 j = W j)) ≤
    (z:ℝ)⁻¹ * avg (fun I W => flag (checkAt C I W ask t c)) := by
  rw [←avg_mul]
  apply avg_digit j
  intro I W
  have eq (i) : checkAt C I (Function.update W j i) ask t c ↔ checkAt C I W ask t c := by
    unfold checkAt;rw [path_digit C I W ask _ _ ht]
  by_cases k : checkAt C I W ask t c <;> simp [eq,k,flag]

def crossed (ask : RuleB n) (L : Fin r) (u : Bool) (t : ℕ) (c : Cell n) :=
  checkAt C I W ask t c ∧ echo C I W t c ≠ bit (paint (boardAt C I W L u)) c

theorem charge_cell (L : Fin r) (hL : L.val+1=r) (u : Bool) (ht : t+1<2*r)
    (c : Cell n) :
    avg (fun I W => flag (crossed C I W ask L u t c)) ≤
      (2*(n:ℝ)⁻¹*(z:ℝ)⁻¹) * avg (fun I W => flag (checkAt C I W ask t c)) := by
  let a : Fin r := ⟨t/2,by omega⟩
  have v := row_ticket C ask t c a (fun _ => a)
  have w := row_ticket C ask t c a (fun W => owner C W c.2 a)
  refine le_trans ?_ ((add_le_add v w).trans ?_)
  · rw [←avg_add]
    apply avg_le
    intro I W
    by_cases err : crossed C I W ask L u t c
    · rw [flag_yes err]
      obtain ⟨e,h|h⟩ := mismatch C I W L hL u a rfl ht c err.2
      · rw [flag_yes (show checkAt C I W ask t c ∧ C c.2 a=W a ∧ _ from ⟨err.1,e,h⟩)]
        exact le_add_of_nonneg_right (flag_nn _)
      rw [flag_yes (show checkAt C I W ask t c ∧ C c.2 a=W a ∧ _ from ⟨err.1,e,h⟩)]
      exact le_add_of_nonneg_left (flag_nn _)
    rw [flag_no err];exact add_nonneg (flag_nn _) (flag_nn _)
  have b := mul_le_mul_of_nonneg_left (digit_ticket C ask c a (t:=t) (by dsimp [a];omega))
    (by positivity : 0 ≤ (n:ℝ)⁻¹)
  linarith only [b]

#print axioms row_ticket
#print axioms charge_cell

end
end RoundBudget

