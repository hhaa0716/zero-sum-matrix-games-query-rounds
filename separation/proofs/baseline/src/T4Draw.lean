import T4Step

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

variable {I J : Type} [Fintype I] [Fintype J]
def tensor (a : I → ℝ) (b : J → ℝ) (t : I × J) := a t.1 * b t.2
theorem prodE (a : I → ℝ) (b : J → ℝ) (f : I × J → ℝ) :
    E (tensor a b) f = E a (fun i => E b (fun j => f (i,j))) := by
  simp only [E,tensor,Fintype.sum_prod_type,mul_sum,mul_assoc]
theorem flipE (a : I → ℝ) (b : J → ℝ) (f : I × J → ℝ) :
    E (tensor a b) f = E b (fun j => E a (fun i => f (i,j))) := by
  rw [prodE]
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
theorem pt {a : I → ℝ} {b : J → ℝ} (ha : Prob a) (hb : Prob b) : Prob (tensor a b) := by
  refine ⟨fun i => mul_nonneg (ha.1 _) (hb.1 _),?_⟩
  simp only [tensor,Fintype.sum_prod_type,← mul_sum,hb.2,mul_one,ha.2]

abbrev Act (n : ℕ) := Fin n × Fin n
def law (z : V n) := tensor (x z) (r z)
theorem pl (z : V n) : Prob (law z) := pt (px z) (pr z)
def b (z p l : V n) (k : Fin n) := (x z k - p k) * (l k / r z k)
def err (z p l : V n) (a : Act n) := (l a.1 - E p l) - b z p l a.2
def pen (z l : V n) (k : Fin n) := (w z k)^3 * (l k/r z k)^2

theorem center (z p l : V n) : E (law z) (err z p l) = 0 := by
  have e : E (r z) (b z p l) = E (x z) l - E p l := by
    rw [E,E,E,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have h := rp z i
    unfold b
    field_simp
  rw [law,prodE]
  simp only [err,E_sub,E_const (pr z),E_const (px z),e,sub_self]

omit [NeZero n] in
theorem prob1 {p : V n} (hp : Prob p) (i : Fin n) : p i ≤ 1 :=
  (single_le_sum (f:=p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

theorem second (z : V n) {p l : V n} (hp : Prob p) (hl : ∀ i, l i ∈ Set.Icc (0:ℝ) 1) :
    E (r z) (fun i => (b z p l i)^2) ≤ 4*n := by
  have q (i : Fin n) : r z i * (b z p l i)^2 ≤ 2*n*(x z i+p i) := by
    have a := (px z).1 i
    have c := hp.1 i
    have d : (x z i-p i)^2 ≤ x z i+p i := by nlinarith [prob1 hp i,prob1 (px z) i]
    have h := rp z i
    have k := np n
    have e : 1 ≤ 2*n*r z i := by
      unfold r
      nlinarith [mul_inv_cancel₀ k.ne',mul_nonneg a k.le]
    have ll : l i^2 ≤ 1 := by nlinarith [(hl i).1,(hl i).2]
    unfold b
    rw [mul_pow, div_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ll (sq_nonneg (x z i-p i)),
      mul_le_mul_of_nonneg_right e (add_nonneg a c)]
  apply (sum_le_sum (s:=univ) (fun i _ => q i)).trans
  rw [← mul_sum,sum_add_distrib,(px z).2,hp.2]
  linarith

theorem variance (z : V n) {p l : V n} (hp : Prob p) (hl : ∀ i, l i ∈ Set.Icc (0:ℝ) 1) :
    E (law z) (fun a => (err z p l a)^2) ≤ 10*n := by
  have lo := E_nn hp (f:=l) (fun i => (hl i).1)
  have hi := (E_mono hp (f:=l) (g:=fun _ => 1) (fun i => (hl i).2)).trans_eq (E_const hp 1)
  have q (a : Act n) : (err z p l a)^2 ≤ 2+2*(b z p l a.2)^2 := by
    have k : (l a.1-E p l)^2 ≤ 1 := by
      nlinarith [show -1 ≤ l a.1 - E p l by linarith [(hl a.1).1],
        show l a.1 - E p l ≤ 1 by linarith [(hl a.1).2]]
    unfold err
    nlinarith [sq_nonneg (l a.1-E p l+b z p l a.2)]
  apply (E_mono (pl z) q).trans
  rw [E_add,E_const (pl z),E_mul,law,prodE]
  simp only [E_const (px z)]
  have h : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  linarith [second z hp hl]

theorem penalty (z : V n) {l : V n} (hl : ∀ i, l i ∈ Set.Icc (0:ℝ) 1) :
    E (law z) (fun a => pen z l a.2) ≤ 2*√(n:ℝ) := by
  rw [law,prodE]
  simp only [E_const (px z)]
  have q (i : Fin n) : r z i * pen z l i ≤ 2*w z i := by
    have h := rp z i
    have j := wp z i
    have k := np n
    have e : w z i ^ 2 ≤ 2*r z i := by
      rw [← wx];unfold r;linarith [inv_pos.mpr k]
    have ll : l i^2 ≤ 1 := by nlinarith [(hl i).1,(hl i).2]
    unfold pen
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ll (sq_nonneg (w z i))]
  apply (sum_le_sum (s:=univ) (fun i _ => q i)).trans
  rw [← mul_sum]
  linarith [ws z]

#print axioms center
#print axioms second
#print axioms variance
#print axioms penalty
end
end Bandit

