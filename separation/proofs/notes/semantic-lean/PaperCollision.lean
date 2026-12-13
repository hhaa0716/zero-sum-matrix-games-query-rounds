import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Review.Collision
open Finset
open scoped Classical
noncomputable section
variable {n r a : ℕ} {strong odd : Bool}
variable {S : ℕ → Finset (Fin n)} {i j : Fin n}

/-- The strong game also pays on the last nested set at its last marked row. -/
def paid (r : ℕ) (strong : Bool) (S : ℕ → Finset (Fin n)) (j : Fin n) (k : ℕ) : Prop :=
  j ∈ S k ∧ (j ∉ S (k+1) ∨ (strong = true ∧ k+1 = r))

def realBit (r : ℕ) (strong : Bool) (S : ℕ → Finset (Fin n))
    (row : ℕ → Fin n) (i j : Fin n) : Prop :=
  ∃ k < r, row k = i ∧ paid r strong S j k

/-- In the odd round the current row is provisionally paid on all of S a.
In the even round its difference set is already available. -/
def simBit (a : ℕ) (odd : Bool) (S : ℕ → Finset (Fin n))
    (row : ℕ → Fin n) (i j : Fin n) : Prop :=
  (∃ k < a, row k = i ∧ j ∈ S k ∧ j ∉ S (k+1)) ∨
  (row a = i ∧ j ∈ S a ∧ (odd = true ∨ j ∉ S (a+1)))

def later (r a : ℕ) (strong : Bool) (S : ℕ → Finset (Fin n)) (j : Fin n) : Finset ℕ :=
  (Ico (a+1) r).filter (paid r strong S j)

def candidates (r a : ℕ) (strong odd : Bool) (S : ℕ → Finset (Fin n)) (j : Fin n) :
    Finset ℕ :=
  later r a strong S j ∪ (if odd then {a} else ∅)

def waiting (a : ℕ) (odd : Bool) (k : ℕ) := a < k ∨ (a = k ∧ odd = true)

private theorem earlier_excluded (nested : ∀ k l, k ≤ l → l ≤ r → S l ⊆ S k)
    {k l : ℕ} (hk : paid r strong S j k) (hl : paid r strong S j l)
    (lr : l < r) (kl : k < l) : False := by
  rcases hk.2 with miss | last
  · exact miss (nested (k+1) l kl lr.le hl.1)
  · omega

theorem unique_later (nested : ∀ k l, k ≤ l → l ≤ r → S l ⊆ S k) :
    (later r a strong S j).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro k hk l hl
  obtain ⟨bk,pk⟩ := mem_filter.mp hk
  obtain ⟨bl,pl⟩ := mem_filter.mp hl
  rcases lt_trichotomy k l with h | h | h
  · exact (earlier_excluded nested pk pl (mem_Ico.mp bl).2 h).elim
  · exact h
  · exact (earlier_excluded nested pl pk (mem_Ico.mp bk).2 h).elim

private theorem count (nested : ∀ k l, k ≤ l → l ≤ r → S l ⊆ S k) :
    (candidates r a strong odd S j).card ≤ if odd then 2 else 1 := by
  have h := unique_later (a:=a) (strong:=strong) (j:=j) nested
  cases odd
  · simpa [candidates] using h
  · simp only [candidates, if_true]
    have hb := card_union_le (later r a strong S j) ({a} : Finset ℕ)
    rw [card_singleton] at hb
    omega

private theorem valid (ha : a < r) {k : ℕ}
    (h : k ∈ candidates r a strong odd S j) : k < r ∧ waiting a odd k := by
  rcases mem_union.mp h with laterHit | current
  · obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp laterHit).1
    exact ⟨hi, Or.inl lo⟩
  split at current
  · obtain rfl := mem_singleton.mp current
    exact ⟨ha, Or.inr ⟨rfl, by assumption⟩⟩
  · exact (notMem_empty k current).elim

theorem locate (ha : a < r) (he : odd = false → a+1 < r)
    (nested : ∀ k l, k ≤ l → l ≤ r → S l ⊆ S k)
    (row : ℕ → Fin n)
    (bad : ¬ (realBit r strong S row i j ↔ simBit a odd S row i j)) :
    j ∈ S (a+1) ∧ ∃ k ∈ candidates r a strong odd S j, row k = i := by
  by_contra no
  apply bad
  constructor
  · rintro ⟨k,hk,hit,pk⟩
    rcases lt_trichotomy k a with earlier | e | after
    · left
      exact ⟨k,earlier,hit,pk.1,pk.2.resolve_right (by omega)⟩
    · subst k
      refine Or.inr ⟨hit,pk.1,?_⟩
      cases odd
      · exact Or.inr (pk.2.resolve_right (by have := he rfl; omega))
      · exact Or.inl rfl
    · exfalso
      exact no ⟨nested _ _ after hk.le pk.1, k,
        mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨after,hk⟩,pk⟩),hit⟩
  · rintro (⟨k,hk,hit,cur,miss⟩ | ⟨hit,cur,h⟩)
    · exact ⟨k,hk.trans ha,hit,cur,Or.inl miss⟩
    refine ⟨a,ha,hit,cur,Or.inl ?_⟩
    intro next
    have o := h.resolve_right (by exact fun z => z next)
    exact no ⟨next, a, mem_union_right _ (by simp [o]), hit⟩

variable {C X : Type} [Fintype C] [Fintype X]

def discrepancy (r a : ℕ) (strong odd : Bool) (S : ℕ → Finset (Fin n))
    (row : X → ℕ → Fin n) (p : X → ℝ) (i j : Fin n) :=
  ∑ x, if ¬ (realBit r strong S (row x) i j ↔ simBit a odd S (row x) i j) then p x else 0

private theorem given_columns (ha : a < r) (he : odd = false → a+1 < r)
    (nested : ∀ k l, k ≤ l → l ≤ r → S l ⊆ S k)
    (row : X → ℕ → Fin n) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (i j : Fin n) (strong : Bool) {b : ℝ} (hb : 0 ≤ b)
    (hit : ∀ k < r, waiting a odd k → (∑ x, if row x k = i then p x else 0) ≤ b) :
    discrepancy r a strong odd S row p i j ≤
      if j ∈ S (a+1) then (if odd then (2:ℝ) else 1) * b else 0 := by
  let I := candidates r a strong odd S j
  let f (k : ℕ) (x : X) := if row x k = i then p x else 0
  have fp (k x) : 0 ≤ f k x := by unfold f; split <;> simp [hp]
  unfold discrepancy
  split
  · calc
      _ ≤ ∑ x, ∑ k ∈ I, f k x := by
        apply sum_le_sum
        intro x _
        split
        · next bad =>
          obtain ⟨k,hk,eq⟩ := (locate ha he nested (row x) bad).2
          exact (show p x = f k x from by simp [f,eq]).le.trans
            (single_le_sum (fun l _ => fp l x) hk)
        · exact sum_nonneg (fun k _ => fp k x)
      _ = ∑ k ∈ I, ∑ x, f k x := sum_comm
      _ ≤ ∑ _k ∈ I, b := by
        apply sum_le_sum
        intro k hk
        obtain ⟨kr,w⟩ := valid ha hk
        exact hit k kr w
      _ = (I.card:ℝ)*b := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hb
        have v := count (a:=a) (strong:=strong) (odd:=odd) (j:=j) nested
        unfold I
        exact_mod_cast v
  · next absent =>
    apply le_of_eq
    apply sum_eq_zero
    intro x _
    split
    · next bad => exact (absent (locate ha he nested (row x) bad).1).elim
    · rfl

/-- A uniform subset can be handled using only fixed size, containment
and symmetry of the individual inclusion probabilities. -/
theorem inclusion (w : C → ℝ) (hw : ∑ c, w c = 1)
    (P : Finset (Fin n)) (U : C → Finset (Fin n)) (t : ℕ)
    (sub : ∀ c, U c ⊆ P) (sz : ∀ c, (U c).card = t)
    (symm : ∀ j ∈ P, ∀ k ∈ P,
       (∑ c, if j ∈ U c then w c else 0) = ∑ c, if k ∈ U c then w c else 0)
    (j : Fin n) :
    (∑ c, if j ∈ U c then w c else 0) ≤ (t:ℝ)/P.card := by
  by_cases hj : j ∈ P
  · have hP : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨j,hj⟩
    apply (le_div_iff₀ hP).mpr
    calc
      _ = ∑ k ∈ P, ∑ c, if j ∈ U c then w c else 0 := by simp [mul_comm]
      _ = ∑ k ∈ P, ∑ c, if k ∈ U c then w c else 0 := by
        exact sum_congr rfl (fun k hk => symm j hj k hk)
      _ = ∑ c, ∑ k ∈ P, if k ∈ U c then w c else 0 := sum_comm
      _ = ∑ c, (t:ℝ) * w c := by
        apply sum_congr rfl
        intro c _
        rw [← sum_filter]
        have eq : P.filter (· ∈ U c) = U c := by
          ext k
          exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub c h,h⟩⟩
        simp [eq,sz]
      _ ≤ (t:ℝ) := by rw [← mul_sum,hw,mul_one]
  · have miss (c : C) : j ∉ U c := fun h => hj (sub c h)
    simp only [if_neg (miss _),sum_const_zero]
    positivity

/-- For any still-hidden position a uniform draw from at least n-r
available rows has the required marginal. Other positions may be dependent. -/
theorem row_marginal (hr : r < n) (p : X → ℝ) (total : ∑ x, p x = 1)
    (v : X → Fin n) (P : Finset (Fin n)) (hP : n-r ≤ P.card)
    (mem : ∀ x, v x ∈ P) (symm : ∀ i ∈ P, ∀ j ∈ P,
      (∑ x, if v x = i then p x else 0) = ∑ x, if v x = j then p x else 0)
    (i : Fin n) : (∑ x, if v x = i then p x else 0) ≤ 1/((n:ℝ)-r) := by
  have h := inclusion p total P (fun x => {v x}) 1
    (by simpa using mem) (by simp) (by simpa [eq_comm] using symm) i
  have b : (n:ℝ) - r ≤ P.card := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show n ≤ P.card+r from Nat.sub_le_iff_le_add.mp hP)
  have d := one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast hr : (r:ℝ) < n)) b
  exact (show (∑ x, if v x = i then p x else 0) ≤ 1/(P.card:ℝ) by
    simpa [eq_comm] using h).trans d

/-- Fix the history before a batch, then the address i,j. The finite law
first draws the remaining column sets and then the remaining marked rows.
Only symmetry of the next column set and row marginals are used.
This includes both games, the final odd round and depth one. -/
theorem one_address (hr : r < n) (ha : a < r) (he : odd = false → a+1 < r)
    (strong : Bool) (i j : Fin n) (S : C → ℕ → Finset (Fin n))
    (nested : ∀ c k l, k ≤ l → l ≤ r → S c l ⊆ S c k)
    (P : Finset (Fin n)) (cur : ∀ c, S c a = P)
    (t : ℕ) (size : ∀ c, (S c (a+1)).card = t)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (total : ∑ c, w c = 1)
    (symm : ∀ j ∈ P, ∀ k ∈ P,
      (∑ c, if j ∈ S c (a+1) then w c else 0) =
       ∑ c, if k ∈ S c (a+1) then w c else 0)
    (row : C → X → ℕ → Fin n) (p : C → X → ℝ) (hp : ∀ c x, 0 ≤ p c x)
    (hit : ∀ c k, k < r → waiting a odd k →
      (∑ x, if row c x k = i then p c x else 0) ≤ 1/((n:ℝ)-r)) :
    let risk := ∑ c, w c * discrepancy r a strong odd (S c) (row c) (p c) i j
    risk ≤ (if odd then (2:ℝ) else 1)/((n:ℝ)-r) * ((t:ℝ)/P.card) ∧
    risk ≤ 2/((n:ℝ)-r) * ((t:ℝ)/P.card) := by
  intro risk
  have pos : 0 < (n:ℝ) - r := sub_pos.mpr (by exact_mod_cast hr)
  let d : ℝ := if odd then 2 else 1
  have dp : 0 ≤ d := by unfold d; split <;> norm_num
  have d2 : d ≤ 2 := by unfold d; split <;> norm_num
  have hsub (c : C) : S c (a+1) ⊆ P := by
    rw [← cur c]
    exact nested c _ _ (by omega) ha
  have h := inclusion w total P (fun c => S c (a+1)) t hsub size symm j
  have out : risk ≤ d/((n:ℝ)-r) * ((t:ℝ)/P.card) := by
    calc
      risk ≤ ∑ c, d/((n:ℝ)-r) * (if j ∈ S c (a+1) then w c else 0) := by
        apply sum_le_sum
        intro c _
        have v := given_columns ha he (nested c) (row c) (p c) (hp c) i j strong
          (by positivity : 0 ≤ 1/((n:ℝ)-r)) (hit c)
        apply (mul_le_mul_of_nonneg_left v (hw c)).trans
        split <;> simp [d,div_eq_mul_inv,mul_comm,mul_left_comm]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h (by positivity)
  exact ⟨out, out.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right d2 pos.le) (div_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg P.card)))⟩

/-- The two finite conditional probability laws need only have symmetric
marginals on the revealed current set of columns and the unused rows.
No numeric collision or inclusion bound is assumed. -/
theorem conditional_error (hr : r < n) (ha : a < r) (he : odd = false → a+1 < r)
    (strong : Bool) (i j : Fin n) (S : C → ℕ → Finset (Fin n))
    (nested : ∀ c k l, k ≤ l → l ≤ r → S c l ⊆ S c k)
    (P : Finset (Fin n)) (cur : ∀ c, S c a = P)
    (t : ℕ) (size : ∀ c, (S c (a+1)).card = t)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (total : ∑ c, w c = 1)
    (symm : ∀ j ∈ P, ∀ k ∈ P,
      (∑ c, if j ∈ S c (a+1) then w c else 0) =
       ∑ c, if k ∈ S c (a+1) then w c else 0)
    (row : C → X → ℕ → Fin n) (p : C → X → ℝ) (hp : ∀ c x, 0 ≤ p c x)
    (norm : ∀ c, ∑ x, p c x = 1)
    (unused : Finset (Fin n)) (large : n-r ≤ unused.card)
    (uniform : ∀ c k, k < r → waiting a odd k →
      (∀ x, row c x k ∈ unused) ∧ ∀ u ∈ unused, ∀ v ∈ unused,
      (∑ x, if row c x k = u then p c x else 0) =
       ∑ x, if row c x k = v then p c x else 0) :
    let risk := ∑ c, w c * discrepancy r a strong odd (S c) (row c) (p c) i j
    risk ≤ (if odd then (2:ℝ) else 1)/((n:ℝ)-r) * ((t:ℝ)/P.card) ∧
    risk ≤ 2/((n:ℝ)-r) * ((t:ℝ)/P.card) := by
  refine one_address hr ha he strong i j S nested P cur t size w hw total symm row p hp ?_
  intro c k hk hidden
  obtain ⟨mem,eq⟩ := uniform c k hk hidden
  exact row_marginal hr (p c) (norm c) (fun x => row c x k) unused large mem eq i

#check conditional_error
#print axioms conditional_error
#check inclusion
#print axioms inclusion
#check one_address
#print axioms one_address
#check row_marginal
#print axioms row_marginal
#check unique_later
#print axioms unique_later
#check locate
#print axioms locate
end
end Review.Collision
