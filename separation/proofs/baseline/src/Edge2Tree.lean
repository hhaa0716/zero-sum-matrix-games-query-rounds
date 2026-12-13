import Edge2Terminal

/-! An arbitrary terminating binary decision tree. Each path can repeat
addresses. The cost is the cardinality of the set of distinct addresses
on that path; neither a fixed horizon nor a pathwise query cap is imposed. -/
namespace Edge2
open Finset
noncomputable section
inductive Tree (m n : ℕ) where
  | done (y : Vec n)
  | ask (i : Fin m) (j : Fin n) (k : Bool → Tree m n)
variable {m n d : ℕ} {h : History m n} {i : Fin m} {j : Fin n} {s u q : ℝ}
def answer (B : Board m n) : Tree m n → Vec n
  | .done y => y
  | .ask i j k => answer B (k (B i j))
def cells (B : Board m n) : Tree m n → Finset (Fin m × Fin n)
  | .done _ => ∅
  | .ask i j k => insert (i,j) (cells B (k (B i j)))
def bill (h : History m n) (t : Tree m n) (B : Board m n) :=
  ((cells B t).filter (fun ij => ij.2 ∉ (h ij.1).seen)).card
def payoff (s : ℝ) (d : ℕ) (h : History m n) (t : Tree m n) (B : Board m n) :=
  (m:ℝ) * success s d (answer B t) B - (2/d)*(bill h t B : ℝ)
theorem startBill (π : ℝ) (t : Tree m n) (B : Board m n) :
    bill (fun _ => prior π) t B = (cells B t).card := by simp [bill,prior]

theorem knownBill (hj : j ∈ (h i).seen) (k : Bool → Tree m n) (B : Board m n) :
    bill h (.ask i j k) B = bill h (k (B i j)) B := by
  simp [bill,cells,filter_insert,hj]
theorem freshBill (hj : j ∉ (h i).seen) (k : Bool → Tree m n) (B : Board m n) (q : ℝ) :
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

theorem knownE (hj : j ∈ (h i).seen) (k : Bool → Tree m n) (s : ℝ) (d : ℕ) :
    E (density (bias s) h) (payoff s d h (.ask i j k)) =
      E (density (bias s) h) (payoff s d h (k ((h i).cache j))) := by
  apply sum_congr rfl
  intro B _
  by_cases hb : density (bias s) h B = 0
  · rw [hb,zero_mul,zero_mul]
  rw [payoff,answer,knownBill hj,cached hj hb]
  rfl

theorem freshE (hj : j ∉ (h i).seen) (k : Bool → Tree m n) (d : ℕ)
    (hs : 0 < s) (hs' : s ≤ 1/32) (hh : ∀ a, Good (h a)) :
    let q := bias s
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
  rw [eq,E_sub,branchE (strictBias hs hs') (hh i) hj F,(densityDist hs hs' hh).const]

theorem adaptive (t : Tree m n) (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1/32)
    (hu : 0 ≤ u) (hh : ∀ i, Good (h i)) :
    E (density (bias s) h) (payoff s d h t) ≤
      m * Real.exp (-(m:ℝ)*u/48) + 2*risk s u d h := by
  induction t generalizing h with
  | done y =>
    have eq : payoff s d h (.done y) = fun B => (m:ℝ) * success s d y B := by
      funext B; simp [payoff,bill,cells,answer]
    rw [eq,E_scale]
    exact terminal y hd hs hs' hu hh
  | ask i j k ih =>
    by_cases hj : j ∈ (h i).seen
    · rw [knownE hj]
      exact ih _ hh
    have hq := strictBias hs hs'
    have l (b : Bool) := mul_le_mul_of_nonneg_left
      (ih b (advanceGood hh hq i j b)) (predpos hq (hh i) b).le
    rw [freshE hj k d hs hs' hh]
    dsimp only
    linear_combination (l true) + (l false) + 2*(riskStep hs hs' hu (hh i) hj d) +
      ((m:ℝ)*Real.exp (-(m:ℝ)*u/48)) * (predone (bias s) (h i))

def priorLaw (m n : ℕ) (s π : ℝ) : Board m n → ℝ :=
  density (bias s) (fun _ => prior π)
def initial (s π u : ℝ) (d : ℕ) := u * drift s ^ d / π + 2*π

theorem expectedCost (t : Tree m n) (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1/32)
    (hu : 0 ≤ u) {π : ℝ} (hπ : Strict π) :
    let P := priorLaw m n s π
    m * E P (fun B => success s d (answer B t) B) -
      (2/d)*E P (fun B => ((cells B t).card:ℝ)) ≤
    m * Real.exp (-(m:ℝ)*u/48) + 2*(m * initial s π u d) := by
  let h : History m n := fun _ => prior π
  have ineq := adaptive t hd hs hs' hu (h:=h) (fun _ => hπ)
  have e : risk s u d h = m * initial s π u d := by
    simp [risk,h,penalty,low,prior,initial,mul_add]
  have f : payoff s d h t = fun B => (m:ℝ) * success s d (answer B t) B -
      (2/d)*((cells B t).card:ℝ) := by
    funext B
    rw [payoff,show bill h t B = _ from startBill π t B]
  rw [e,f,E_sub,E_scale,E_scale] at ineq
  exact ineq

#print axioms adaptive
#print axioms expectedCost
end
end Edge2
