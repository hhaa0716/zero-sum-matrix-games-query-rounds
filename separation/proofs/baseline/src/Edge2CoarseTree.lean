import Edge2CoarseTerminal
import Edge2CoarseMarks

namespace Edge2.Coarse
open Finset
noncomputable section
variable {m n d : ℕ} {h : History m n} {i : Fin m} {j : Fin n} {s q : Rates} {u : ℝ}
def payoff (s : Rates) (d : ℕ) (h : History m n) (t : Tree m n) (B : Board m n) :=
  (m:ℝ) * success s d (answer B t) B - (2/d)*(bill h t B : ℝ)
theorem freshBill (hj : j ∉ (h i).seen) (k : Bool → Tree m n) (B : Board m n) (q : Rates) :
    bill h (.ask i j k) B =
      bill (advance q h i j (B i j)) (k (B i j)) B + 1 := by
  let C := cells B (k (B i j))
  let H := advance q h i j (B i j)
  have eq : (insert (i,j) C).filter (fun ij => ij.2 ∉ (h ij.1).seen) =
      insert (i,j) (C.filter (fun ij => ij.2 ∉ (H ij.1).seen)) := by
    ext ij
    obtain ⟨a,b⟩ := ij
    by_cases e : a=i
    · subst a
      by_cases f : b=j
      · subst b; simp [hj]
      · simp [H,advance,push,f]
    · simp [H,advance,e]
  unfold bill
  rw [cells,eq,card_insert_of_notMem]
  simp [H,advance,push]

theorem incompatible {a : State n} (hj : j ∈ a.seen) {x : Row n}
    (he : x j ≠ a.cache j) (p : ℝ) : bits (full p a) x = 0 := by
  apply prod_eq_zero (mem_univ j)
  change atom (full p a j) (x j) = 0
  rw [full,if_pos hj,observedAtom,flag_no he]

theorem cached {B : Board m n} (hj : j ∈ (h i).seen) (hb : density q h B ≠ 0) :
    B i j = (h i).cache j := by
  by_contra ne
  apply hb
  apply prod_eq_zero (mem_univ i)
  change law q (h i) (B i) = 0
  rw [law,incompatible hj ne,incompatible hj ne,mul_zero,mul_zero,add_zero]

theorem knownE (hj : j ∈ (h i).seen) (k : Bool → Tree m n) (s : Rates) (d : ℕ) :
    E (density s h) (payoff s d h (.ask i j k)) =
      E (density s h) (payoff s d h (k ((h i).cache j))) := by
  apply sum_congr rfl
  intro B _
  by_cases hb : density s h B = 0
  · rw [hb,zero_mul,zero_mul]
  rw [payoff,answer,knownBill hj,cached hj hb]
  rfl

theorem freshE (hj : j ∉ (h i).seen) (k : Bool → Tree m n) (d : ℕ)
    (hs : OK s) (hh : ∀ a, Good (h a)) :
    let q := s
    let F := fun b => payoff s d (advance q h i j b) (k b)
    E (density q h) (payoff s d h (.ask i j k)) =
      pred q (h i) true * E (density q (advance q h i j true)) (F true) +
      pred q (h i) false * E (density q (advance q h i j false)) (F false) - 2/d := by
  intro q F
  have eq : payoff s d h (.ask i j k) = fun B => F (B i j) B - 2/d := by
    funext B
    unfold F payoff
    rw [answer,freshBill hj k B q,Nat.cast_add,Nat.cast_one]
    ring
  rw [eq,E_sub,branchE hs (hh i) hj F,(densityDist hs hh).const]

theorem adaptive (t : Tree m n) (hd : 0 < d) (hs : OK s)
    (hu : Strict u) (hh : ∀ i, Reach s u (h i)) :
    E (density s h) (payoff s d h t) ≤
      m * Real.exp (-(m:ℝ)*delta s u d/2) + 2*risk d h := by
  induction t generalizing h with
  | done y =>
    have eq : payoff s d h (.done y) = fun B => (m:ℝ) * success s d y B := by
      funext B; simp [payoff,bill,cells,answer]
    rw [eq,E_scale]
    exact terminal y hd hs hu hh
  | ask i j k ih =>
    by_cases hj : j ∈ (h i).seen
    · rw [knownE hj]
      exact ih _ hh
    have hq := hs
    have l (b : Bool) := mul_le_mul_of_nonneg_left
      (ih b (nextReach hs hu hh hj b)) (predpos hq (hh i).1 b).le
    rw [freshE hj k d hs (fun a => (hh a).1)]
    dsimp only
    have l1 := l true
    have l0 := l false
    rw [riskStep s d hj] at l1 l0
    linear_combination l1 + l0 +
      ((m:ℝ)*Real.exp (-(m:ℝ)*delta s u d/2) + 2*(risk d h + 1/d)) * (predone s (h i))

theorem expectedCost (t : Tree m n) (hd : 0 < d) (hs : OK s) (hu : Strict u) :
    let P := priorLaw m n s u
    m * E P (fun B => success s d (answer B t) B) -
      (2/d)*E P (fun B => ((cells B t).card:ℝ)) ≤
    m * Real.exp (-(m:ℝ)*delta s u d/2) := by
  let h : History m n := fun _ => prior u
  have hh : ∀ i, Reach s u (h i) := fun _ => ⟨hu,by simp [h,prior]⟩
  have ineq := adaptive t hd hs hu hh
  have e : risk d h = 0 := by simp [risk,h,count,prior]
  have f : payoff s d h t = fun B => (m:ℝ) * success s d (answer B t) B -
      (2/d)*((cells B t).card:ℝ) := by
    funext B
    rw [payoff,show bill h t B = _ from startBill u t B]
  rw [e,mul_zero,add_zero,f,E_sub,E_scale,E_scale] at ineq
  exact ineq

#print axioms adaptive
#print axioms expectedCost
end
end Edge2.Coarse
