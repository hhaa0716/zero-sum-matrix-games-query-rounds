import G7General

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open Finset Batch2
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

namespace HalfResponse

def point (i : Fin n) : Mix (Fin n) :=
  ⟨fun a => if a = i then 1 else 0,
    fun a => by dsimp only; split <;> norm_num, by simp⟩

def half (i : Fin n) : Mix (Fin n) :=
  ⟨fun a => ((point 0).val a + (point i).val a) / 2, by
    intro a
    exact div_nonneg (add_nonneg ((point 0).property.1 a) ((point i).property.1 a)) (by norm_num),
    by rw [← sum_div, sum_add_distrib, (point 0).property.2, (point i).property.2]; norm_num⟩

omit [NeZero n] in
theorem ep (i : Fin n) (g : Fin n → ℝ) : E (point i).val g = g i := by
  simp [E,point,ite_mul]

theorem eh (i : Fin n) (g : Fin n → ℝ) :
    E (half i).val g = (g 0 + g i) / 2 := by
  rw [show (g 0 + g i) / 2 = (E (point 0).val g + E (point i).val g) / 2 by rw [ep,ep]]
  simp only [E,half,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]

/-- Column j is best against the initial row, and row i is best against j. -/
theorem half_nash {A : Bi n} (ha : bounded A) {i j : Fin n}
    (hj : ∀ k : Fin n, (A (0,k)).2 ≤ (A (0,j)).2)
    (hi : ∀ k : Fin n, (A (k,j)).1 ≤ (A (i,j)).1) :
    Nash A (1/2) (half i,point j) := by
  constructor
  · intro k
    simp only [rowU,ep,eh]
    have low : (0:ℝ) ≤ (A (0,j)).1 := by exact_mod_cast (ha (0,j)).1.1
    have high : ((A (i,j)).1:ℝ) ≤ 1 := by exact_mod_cast (ha (i,j)).1.2
    have near : ((A (k,j)).1:ℝ) ≤ (A (i,j)).1 := by exact_mod_cast hi k
    linarith
  · intro k
    simp only [colU,ep,eh]
    have low : (0:ℝ) ≤ (A (i,j)).2 := by exact_mod_cast (ha (i,j)).2.1
    have high : ((A (i,k)).2:ℝ) ≤ 1 := by exact_mod_cast (ha (i,k)).2.2
    have near : ((A (0,k)).2:ℝ) ≤ (A (0,j)).2 := by exact_mod_cast hj k
    linarith

def best (g : Fin n → ℚ) : Fin n :=
  (univ.exists_max_image g univ_nonempty).choose

theorem best_le (g : Fin n → ℚ) (i : Fin n) : g i ≤ g (best g) :=
  (univ.exists_max_image g univ_nonempty).choose_spec.2 i (mem_univ _)

/-- A decoder is defined even on inconsistent reports. -/
def extendsAnswers (tr : Report n) (A : Bi n) : Prop :=
  ∀ b ∈ tr, ∀ p ∈ b, p.2 = A p.1

def decode (tr : Report n) : Bi n :=
  if h : ∃ A, extendsAnswers tr A then h.choose else fun _ => (0,0)

omit [NeZero n] in
theorem agree {A B : Bi n} {tr : Report n} (ha : extendsAnswers tr A)
    (hb : extendsAnswers tr B) (c : Cell n) (hc : c ∈ addresses tr) : A c = B c := by
  induction tr with
  | nil => simp [addresses] at hc
  | cons b tr ih =>
    change c ∈ addresses tr ∪ (b.map Prod.fst).toFinset at hc
    rcases mem_union.mp hc with h|h
    · exact ih (fun l hl => ha l (List.mem_cons_of_mem _ hl))
        (fun l hl => hb l (List.mem_cons_of_mem _ hl)) h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact (ha b (List.mem_cons_self ..) p hp).symm.trans (hb b (List.mem_cons_self ..) p hp)

omit [NeZero n] in
theorem consistent (ask : Rule (Cell n) (ℚ × ℚ)) (A : Bi n) (k : ℕ) :
    extendsAnswers (Adaptive.run ask (fun _ => A) k) A := by
  induction k with
  | zero => simp [extendsAnswers,Adaptive.run]
  | succ k ih =>
    intro b hb p hp
    rw [Adaptive.run] at hb
    rcases List.mem_cons.mp hb with rfl | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
      rfl
    · exact ih b h p hp

omit [NeZero n] in
theorem known (ask : Rule (Cell n) (ℚ × ℚ)) (A : Bi n) (k : ℕ)
    (c : Cell n) (hc : c ∈ addresses (Adaptive.run ask (fun _ => A) k)) :
    decode (Adaptive.run ask (fun _ => A) k) c = A c := by
  have existsA : ∃ B, extendsAnswers (Adaptive.run ask (fun _ => A) k) B :=
    ⟨A,consistent ask A k⟩
  rw [decode,dif_pos existsA]
  exact agree existsA.choose_spec (consistent ask A k) c hc

omit [NeZero n] in
theorem addr_succ (ask : Rule (Cell n) (ℚ × ℚ)) (A : Bi n) (k : ℕ) :
    addresses (Adaptive.run ask (fun _ => A) (k+1)) =
    addresses (Adaptive.run ask (fun _ => A) k) ∪
      (ask k (Adaptive.run ask (fun _ => A) k)).toFinset := by
  rw [Adaptive.run]
  simp [addresses,List.map_map,Function.comp_def]

def first (n : ℕ) [NeZero n] : Finset (Cell n) :=
  univ.image (fun j : Fin n => ((0 : Fin n),j))

def rest (j : Fin n) : Finset (Cell n) :=
  (univ.erase 0).image (fun i : Fin n => (i,j))

def col (A : Bi n) := best (fun j => (A (0,j)).2)
def row (A : Bi n) := best (fun i => (A (i,col A)).1)

def plan (n : ℕ) [NeZero n] : Rule (Cell n) (ℚ × ℚ)
  | 0, _ => (first n).toList
  | 1, tr => (rest (col (decode tr))).toList
  | _+2, _ => []

def output (tr : Report n) : Actions n := (half (row (decode tr)),point (col (decode tr)))
def trace (A : Bi n) (k : ℕ) : Report n := Adaptive.run (plan n) (fun _ => A) k

theorem col_eq (A : Bi n) (k : ℕ) (h : first n ⊆ addresses (trace A k)) :
    col (decode (trace A k)) = col A := by
  have h0 (j : Fin n) : decode (trace A k) (0,j) = A (0,j) :=
    known (plan n) A k _ (h (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
  unfold col
  simp only [h0]

theorem first_eq (A : Bi n) : addresses (trace A 1) = first n := by
  unfold trace
  rw [addr_succ]
  simp [Adaptive.run,addresses,plan]

theorem two_eq (A : Bi n) : addresses (trace A 2) = first n ∪ rest (col A) := by
  have e := col_eq A 1 (first_eq A).ge
  unfold trace at *
  rw [addr_succ,plan,toList_toFinset,e]
  exact congrArg (fun s => s ∪ rest (col A)) (first_eq A)

theorem stable_eq (A : Bi n) (k : ℕ) (hk : 2 ≤ k) :
    addresses (trace A k) = first n ∪ rest (col A) := by
  induction k, hk using Nat.le_induction with
  | base => exact two_eq A
  | succ k hk ih =>
    have e : ∀ tr, plan n k tr = [] := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm]
      intro tr
      rfl
    unfold trace at *
    rw [addr_succ,e,ih]
    simp

theorem recover (A : Bi n) (k : ℕ) (hk : 2 ≤ k) :
    output (trace A k) = (half (row A),point (col A)) := by
  have he := stable_eq A k hk
  have ec := col_eq A k (by rw [he]; exact subset_union_left)
  have hc (i : Fin n) : decode (trace A k) (i,col A) = A (i,col A) := by
    apply known
    change (i,col A) ∈ addresses (trace A k)
    rw [he]
    by_cases hz : i=0
    · subst i
      exact mem_union_left _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_erase.mpr ⟨hz,mem_univ _⟩,rfl⟩)
  unfold output row
  simp only [ec,hc]

theorem cost (j : Fin n) : (first n ∪ rest j).card ≤ 2*n - 1 := by
  have a : (first n).card ≤ n := by
    unfold first
    exact card_image_le.trans (by simp)
  have b : (rest j).card ≤ n-1 := by
    unfold rest
    exact card_image_le.trans (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin])
  have hn := NeZero.pos n
  exact (card_union_le _ _).trans (by omega)

end HalfResponse
open HalfResponse

/-- Two actual history-dependent batches give a half-approximate Nash equilibrium.
The second batch omits the intersection. All subsequent batches are empty. -/
theorem g2Upper (n : ℕ) [NeZero n] :
    ∃ (ask : Rule (Cell n) (ℚ × ℚ)) (out : Report n → Actions n),
    ∀ A : Bi n, bounded A → ∀ k : ℕ, 2 ≤ k →
      let h := Adaptive.run ask (fun _ => A) k
      (addresses h).card ≤ 2*n-1 ∧ Nash A (1/2) (out h) ∧
      addresses h = addresses (Adaptive.run ask (fun _ => A) 2) ∧
      out h = out (Adaptive.run ask (fun _ => A) 2) := by
  refine ⟨plan n,output,?_⟩
  intro A ha k hk
  have h := stable_eq A k hk
  have y := recover A k hk
  refine ⟨?_,?_,h.trans (two_eq A).symm,y.trans (recover A 2 le_rfl).symm⟩
  · change (addresses (trace A k)).card ≤ _
    rw [h]
    exact cost _
  · change Nash A (1/2) (output (trace A k))
    rw [y]
    exact half_nash ha (best_le (fun j => (A (0,j)).2)) (best_le (fun i => (A (i,col A)).1))

#print axioms g2Upper
end
end Complexity
