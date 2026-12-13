import Edge2Tree
import Edge2Sample

/-! Coarse variant of the same binary posterior kernel. The ordinary row
has parameter p, a marked row has parameter q. -/
namespace Edge2.Coarse
open Finset
noncomputable section
structure Rates where
  p : ℝ
  q : ℝ
  e : ℝ
  s : ℝ
def threshold (q : Rates) := q.p+q.e+q.s
structure OK (q : Rates) : Prop where
  hp : Strict q.p
  hq : Strict q.q
  pq : q.p ≤ q.q
  he : 0 < q.e
  hs : 0 < q.s
  small : threshold q < q.q/2
variable {n m : ℕ} {q : Rates} {a : State n} {j : Fin n}
def law (q : Rates) (a : State n) (x : Row n) : ℝ :=
  (1-a.rho)*bits (full q.p a) x + a.rho*bits (full q.q a) x
theorem reg (a : State n) {p : ℝ} (hp : Strict p) (j : Fin n) : Valid (full p a j) := by
  unfold full
  split
  · cases a.cache j <;> norm_num [Valid,bit]
  · exact ⟨hp.1.le,hp.2.le⟩
theorem lawDist (ha : Good a) (hq : OK q) : Dist (law q a) := by
  have d0 := bitsDist fun j => (reg a hq.hp j)
  have d1 := bitsDist fun j => (reg a hq.hq j)
  constructor
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) (d0.1 x))
      (mul_nonneg ha.1.le (d1.1 x))
  · unfold law
    rw [sum_add_distrib,← mul_sum,← mul_sum,d0.2,d1.2];ring

theorem lawE (q : Rates) (a : State n) (f : Row n → ℝ) :
    E (law q a) f = (1-a.rho)*E (bits (full q.p a)) f + a.rho*E (bits (full q.q a)) f := by
  unfold E law
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

def pred (q : Rates) (a : State n) (b : Bool) :=
  (1-a.rho)*atom q.p b + a.rho*atom q.q b
def posterior (q : Rates) (a : State n) (b : Bool) :=
  a.rho*atom q.q b / pred q a b
def push (q : Rates) (a : State n) (j : Fin n) (b : Bool) : State n :=
  ⟨insert j a.seen, Function.update a.cache j b, posterior q a b⟩
def density (q : Rates) (h : History m n) : Board m n → ℝ :=
  product (fun i => law q (h i))
def advance (q : Rates) (h : History m n) (i : Fin m) (j : Fin n) (b : Bool) : History m n :=
  Function.update h i (push q (h i) j b)

theorem predpos (hq : OK q) (ha : Good a) (b : Bool) : 0 < pred q a b :=
  add_pos (mul_pos (sub_pos.mpr ha.2) (atompos hq.hp b))
    (mul_pos ha.1 (atompos hq.hq b))
theorem predone (q : Rates) (a : State n) : pred q a true + pred q a false = 1 := by
  simp [pred,atom];ring
theorem bayes (hq : OK q) (ha : Good a) (b : Bool) :
    pred q a b * posterior q a b = a.rho * atom q.q b := by
  rw [posterior,mul_div_cancel₀ _ (predpos hq ha b).ne']
theorem pushGood (hq : OK q) (ha : Good a) (j : Fin n) (b : Bool) :
    Good (push q a j b) := by
  refine ⟨div_pos (mul_pos ha.1 (atompos hq.hq b)) (predpos hq ha b),?_⟩
  change a.rho * atom q.q b / pred q a b < 1
  rw [div_lt_iff₀ (predpos hq ha b),one_mul]
  exact lt_add_of_pos_left _ (mul_pos (sub_pos.mpr ha.2)
    (atompos hq.hp b))

theorem bitsUpdate (hj : j ∉ a.seen) (p : ℝ) (q : Rates) (b : Bool) (x : Row n) :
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

theorem rowUpdate (hq : OK q) (ha : Good a) (hj : j ∉ a.seen) (b : Bool) (x : Row n) :
    pred q a b * law q (push q a j b) x = flag (x j = b)*law q a x := by
  have hp : pred q a b * (push q a j b).rho = a.rho*atom q.q b := bayes hq ha b
  have hn : pred q a b * (1-(push q a j b).rho) = (1-a.rho)*atom q.p b := by
    rw [mul_sub,hp,pred]
    ring
  unfold law
  rw [mul_add,← mul_assoc,hn,← mul_assoc (pred q a b),hp,mul_assoc,mul_assoc a.rho,
    bitsUpdate hj,bitsUpdate hj]
  ring

theorem boardUpdate {h : History m n} {i : Fin m} (hq : OK q) (ha : Good (h i))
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

theorem branchE {h : History m n} {i : Fin m} (hq : OK q) (ha : Good (h i))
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

theorem advanceGood {h : History m n} (ha : ∀ i, Good (h i)) (hq : OK q)
    (i : Fin m) (j : Fin n) (b : Bool) (k : Fin m) : Good (advance q h i j b k) := by
  by_cases e : k=i
  · subst k; rw [advance,Function.update_self];exact pushGood hq (ha i) j b
  rw [advance,Function.update_of_ne e]
  exact ha k

#print axioms branchE
#print axioms boardUpdate
end
end Edge2.Coarse
