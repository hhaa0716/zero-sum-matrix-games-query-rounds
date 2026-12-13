import Edge2StairTerminal

namespace Edge2.Coarse.Stair
open Finset
noncomputable section
variable {m n d D L : ℕ} {h : History m n} {i : Fin m} {j : Fin n} {s q : Rates} {u v p : ℝ}
def payoff (s : Rates) (u : ℝ) (D d : ℕ) (h : History m n) (t : Tree m n) (B : Board m n) :=
  (m:ℝ) * flag (ok s u D (answer B t) B) - (2/d)*(bill h t B : ℝ)
theorem knownE (hj : j ∈ (h i).seen) (k : Bool → Tree m n) (s : Rates) (d : ℕ) :
    E (density s h) (payoff s u D d h (.ask i j k)) =
      E (density s h) (payoff s u D d h (k ((h i).cache j))) := by
  apply sum_congr rfl
  intro B _
  by_cases hb : density s h B = 0
  · rw [hb,zero_mul,zero_mul]
  rw [payoff,answer,knownBill hj,cached hj hb]
  rfl

theorem freshE (hj : j ∉ (h i).seen) (k : Bool → Tree m n) (d : ℕ)
    (hs : OK s) (hh : ∀ a, Good (h a)) :
    let q := s
    let F := fun b => payoff s u D d (advance q h i j b) (k b)
    E (density q h) (payoff s u D d h (.ask i j k)) =
      pred q (h i) true * E (density q (advance q h i j true)) (F true) +
      pred q (h i) false * E (density q (advance q h i j false)) (F false) - 2/d := by
  intro q F
  have eq : payoff s u D d h (.ask i j k) = fun B => F (B i j) B - 2/d := by
    funext B
    unfold F payoff
    rw [answer,freshBill hj k B q,Nat.cast_add,Nat.cast_one]
    ring
  rw [eq,E_sub,branchE hs (hh i) hj F,(densityDist hs hh).const]

theorem adaptive (t : Tree m n) (c : Config s p u v d D L)
    (hh : ∀ i, Reach s p (h i)) :
    E (density s h) (payoff s u D d h t) ≤
      m * loss s p u v m D + 2*risk d h := by
  induction t generalizing h with
  | done y =>
    have eq : payoff s u D d h (.done y) = fun B => (m:ℝ) * flag (ok s u D y B) := by
      funext B; simp [payoff,bill,cells,answer]
    rw [eq,E_scale]
    exact terminal y c hh
  | ask i j k ih =>
    by_cases hj : j ∈ (h i).seen
    · rw [knownE hj]
      exact ih _ hh
    have hq := c.hr
    have l (b : Bool) := mul_le_mul_of_nonneg_left
      (ih b (nextReach c.hr c.hp hh hj b)) (predpos hq (hh i).1 b).le
    rw [freshE hj k d c.hr (fun a => (hh a).1)]
    dsimp only
    have l1 := l true
    have l0 := l false
    rw [riskStep s d hj] at l1 l0
    linear_combination l1 + l0 +
      ((m:ℝ)*loss s p u v m D + 2*(risk d h + 1/d)) * (predone s (h i))

theorem expectedCost (t : Tree m n) (c : Config s p u v d D L) :
    let P := priorLaw m n s p
    m * E P (fun B => flag (ok s u D (answer B t) B)) -
      (2/d)*E P (fun B => ((cells B t).card:ℝ)) ≤
    m * loss s p u v m D := by
  let h : History m n := fun _ => prior p
  have hh : ∀ i, Reach s p (h i) := fun _ => ⟨c.hp,by simp [h,prior]⟩
  have ineq := adaptive t c hh
  have e : risk d h = 0 := by simp [risk,h,count,prior]
  have f : payoff s u D d h t = fun B => (m:ℝ) * flag (ok s u D (answer B t) B) -
      (2/d)*((cells B t).card:ℝ) := by
    funext B
    rw [payoff,show bill h t B = _ from startBill p t B]
  rw [e,mul_zero,add_zero,f,E_sub,E_scale,E_scale] at ineq
  exact ineq

#print axioms adaptive
#print axioms expectedCost
end
end Edge2.Coarse.Stair
