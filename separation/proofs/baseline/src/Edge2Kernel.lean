import Edge2Row

/-! Exact posterior on complete boards. After observing one new bit the
updated product density vanishes on incompatible boards and coincides
with the conditional law on the compatible cylinder. -/
namespace Edge2
open Finset
noncomputable section
variable {n m : ℕ} {q : ℝ} {a : State n} {j : Fin n}
def Strict (q : ℝ) := 0 < q ∧ q < 1
def pred (q : ℝ) (a : State n) (b : Bool) :=
  (1-a.rho)*atom (1/2) b + a.rho*atom q b
def posterior (q : ℝ) (a : State n) (b : Bool) :=
  a.rho*atom q b / pred q a b
def push (q : ℝ) (a : State n) (j : Fin n) (b : Bool) : State n :=
  ⟨insert j a.seen, Function.update a.cache j b, posterior q a b⟩
abbrev History (m n : ℕ) := Fin m → State n
def density (q : ℝ) (h : History m n) : Board m n → ℝ :=
  product (fun i => law q (h i))
def advance (q : ℝ) (h : History m n) (i : Fin m) (j : Fin n) (b : Bool) : History m n :=
  Function.update h i (push q (h i) j b)

theorem atompos (hq : Strict q) (b : Bool) : 0 < atom q b := by
  obtain ⟨a,c⟩ := hq
  cases b <;> simp [atom,a,c]
theorem predpos (hq : Strict q) (ha : Good a) (b : Bool) : 0 < pred q a b :=
  add_pos (mul_pos (sub_pos.mpr ha.2) (atompos (q:=1/2) (by constructor <;> norm_num) b))
    (mul_pos ha.1 (atompos hq b))
theorem predone (q : ℝ) (a : State n) : pred q a true + pred q a false = 1 := by
  simp [pred,atom];ring
theorem bayes (hq : Strict q) (ha : Good a) (b : Bool) :
    pred q a b * posterior q a b = a.rho * atom q b := by
  rw [posterior,mul_div_cancel₀ _ (predpos hq ha b).ne']
theorem pushGood (hq : Strict q) (ha : Good a) (j : Fin n) (b : Bool) :
    Good (push q a j b) := by
  refine ⟨div_pos (mul_pos ha.1 (atompos hq b)) (predpos hq ha b),?_⟩
  change a.rho * atom q b / pred q a b < 1
  rw [div_lt_iff₀ (predpos hq ha b),one_mul]
  exact lt_add_of_pos_left _ (mul_pos (sub_pos.mpr ha.2)
    (atompos (q:=1/2) (by constructor <;> norm_num) b))

theorem observedAtom (b c : Bool) : atom (bit b) c = flag (c=b) := by
  cases b <;> cases c <;> simp [bit,atom,flag]
theorem bitsUpdate (hj : j ∉ a.seen) (p q : ℝ) (b : Bool) (x : Row n) :
    atom p b * bits (full p (push q a j b)) x =
      flag (x j = b) * bits (full p a) x := by
  have eq : ∏ k ∈ univ.erase j, atom (full p (push q a j b) k) (x k) =
      ∏ k ∈ univ.erase j, atom (full p a k) (x k) := by
    apply prod_congr rfl
    intro k hk
    simp [push,full,(mem_erase.mp hk).1]
  unfold bits product
  rw [← prod_erase_mul _ (fun k => atom (full p (push q a j b) k) (x k)) (mem_univ j),
      ← prod_erase_mul _ (fun k => atom (full p a k) (x k)) (mem_univ j),eq]
  have hp : full p (push q a j b) j = bit b := by simp [full,push]
  have ho : full p a j = p := by simp [full,hj]
  rw [hp,ho,observedAtom]
  by_cases h : x j = b
  · rw [h]; ring
  · rw [flag_no h];ring

theorem rowUpdate (hq : Strict q) (ha : Good a) (hj : j ∉ a.seen) (b : Bool) (x : Row n) :
    pred q a b * law q (push q a j b) x = flag (x j = b)*law q a x := by
  have hp : pred q a b * (push q a j b).rho = a.rho*atom q b := bayes hq ha b
  have hn : pred q a b * (1-(push q a j b).rho) = (1-a.rho)*atom (1/2) b := by
    rw [mul_sub,hp,pred]
    ring
  unfold law
  rw [mul_add,← mul_assoc,hn,← mul_assoc (pred q a b),hp,mul_assoc,mul_assoc a.rho,
    bitsUpdate hj,bitsUpdate hj]
  ring

theorem boardUpdate {h : History m n} {i : Fin m} (hq : Strict q) (ha : Good (h i))
    (hj : j ∉ (h i).seen) (b : Bool) (B : Board m n) :
    pred q (h i) b * density q (advance q h i j b) B =
      flag (B i j=b)*density q h B := by
  have eq : ∏ k ∈ univ.erase i, law q (advance q h i j b k) (B k) =
      ∏ k ∈ univ.erase i, law q (h k) (B k) := by
    apply prod_congr rfl
    intro k hk
    rw [advance,Function.update_of_ne (mem_erase.mp hk).1]
  unfold density product
  rw [← prod_erase_mul _ (fun k => law q (advance q h i j b k) (B k)) (mem_univ i),
      ← prod_erase_mul _ (fun k => law q (h k) (B k)) (mem_univ i),eq,
      advance, Function.update_self, mul_left_comm, rowUpdate hq ha hj]
  ring

theorem branchE {h : History m n} {i : Fin m} (hq : Strict q) (ha : Good (h i))
    (hj : j ∉ (h i).seen) (F : Bool → Board m n → ℝ) :
    E (density q h) (fun B => F (B i j) B) =
      pred q (h i) true * E (density q (advance q h i j true)) (F true) +
      pred q (h i) false * E (density q (advance q h i j false)) (F false) := by
  unfold E
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  rw [← mul_assoc,← mul_assoc (pred q (h i) false),boardUpdate hq ha hj,boardUpdate hq ha hj]
  dsimp only
  cases e : B i j <;> simp [flag]

theorem advanceGood {h : History m n} (ha : ∀ i, Good (h i)) (hq : Strict q)
    (i : Fin m) (j : Fin n) (b : Bool) (k : Fin m) : Good (advance q h i j b k) := by
  by_cases e : k=i
  · subst k; rw [advance,Function.update_self];exact pushGood hq (ha i) j b
  rw [advance,Function.update_of_ne e]
  exact ha k

#print axioms branchE
#print axioms boardUpdate
end
end Edge2
