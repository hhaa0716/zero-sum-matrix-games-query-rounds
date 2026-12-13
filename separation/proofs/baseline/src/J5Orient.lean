import J5Net
import J5Hybrid
import T4Pair

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b σ : ℝ} {i : Fin n} {v : Row n} {c : Cell n}

open scoped Classical

def lines (e : Cell n ≃ Cell n) (f : Bool ≃ Bool) (A : Board n) (i j : Fin n) :=
  f (A (e (i,j)))

theorem change (e : Cell n ≃ Cell n) (f : Bool ≃ Bool) (p : Cell n → Law Bool)
    (R : Fin n → Row n)
    (map : ∀ i j b, (p (e (i,j))).wt b = Edge2.atom (R i j) (f b))
    (G : Edge2.Board n n → ℝ) :
    (Law.joint p).E (fun A => G (lines e f A)) =
      Edge2.E (Edge2.product (fun i => Edge2.bits (R i))) G := by
  let E : Board n ≃ Edge2.Board n n := {
    toFun := lines e f
    invFun := fun B c => f.symm (B (e.symm c).1 (e.symm c).2)
    left_inv := by intro A;funext c;simp [lines]
    right_inv := by intro B;funext i j;simp [lines] }
  have eq (A : Board n) : (Law.joint p).wt A =
      Edge2.product (fun i => Edge2.bits (R i)) (E A) := by
    change (∏ c, (p c).wt (A c)) = _
    rw [← Equiv.prod_comp e (fun c => (p c).wt (A c)), Fintype.prod_prod_type]
    simp only [map];rfl
  simp only [Law.E,eq]
  exact Equiv.sum_comp E (fun B => Edge2.product (fun i => Edge2.bits (R i)) B * G B)

variable {l : ℕ} {d s : ℝ}
theorem net (e : Cell n ≃ Cell n) (f : Bool ≃ Bool) (p : Cell n → Law Bool)
    (R : Fin n → Row n) (map : ∀ i j b, (p (e (i,j))).wt b = Edge2.atom (R i j) (f b))
    (P : Fin n → Prop) (hv : ∀ i j, Edge2.Valid (R i j))
    (active : ∀ i, P i → ∀ j, Edge2.Regular (R i j) ∧ d ≤ R i j)
    (hl : 0 < l) (hs : 0 < s) (hscale : 96 ≤ (l:ℝ)*s^2)
    (bad : Board n → Prop) (hbad : ∀ A, bad A →
      ∃ y, Edge2.Dist y ∧ ∀ i, Edge2.pay y (lines e f A i) ≤ d-s) :
    (Law.joint p).E (fun A => flag (bad A)) ≤
      ((n+l-1).choose l:ℝ) * ∏ i, tilt (1/4) (P i) := by
  let event (M : Sym (Fin n) l) (A : Board n) := J5Net.event P d M (lines e f A)
  have bound (M : Sym (Fin n) l) :
      (Law.joint p).E (fun A => flag (event M A)) ≤ ∏ i, tilt (1/4) (P i) := by
    exact (change e f p R map (fun B => Edge2.flag (J5Net.event P d M B))).le.trans
      (J5Net.union hv active M)
  have h := (Law.joint p).union event bound
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at h
  refine le_trans ((Law.joint p).mono fun A => bad_of (fun no yes => ?_)) h
  obtain ⟨y,hy,fit⟩ := hbad A yes
  exact no (J5Net.witness hl hs hscale hy (lines e f A) fit P)

def flip : Bool ≃ Bool := (show Function.Involutive Bool.not by intro b;cases b <;> rfl).toPerm

theorem weak [NeZero n] (A : Board n) (bad : 1/2-3*s < value A) :
    ∃ y, Edge2.Dist y ∧ ∀ i,
      Edge2.pay y (lines (Equiv.prodComm _ _) flip A i) ≤ 1/2+4*s-s := by
  let g := Bandit.Game.make (table A) (by intro i j;unfold table val;split <;> simp)
  refine ⟨g.p,g.hp,fun j => ?_⟩
  have ex : g.v = value A := g.exact
  have eq (i : Fin n) : Edge2.bit (lines (Equiv.prodComm _ _) flip A j i) = 1-table A i j := by
    change Edge2.bit (!A (i,j)) = 1-val (A (i,j))
    cases A (i,j) <;> norm_num [Edge2.bit,val]
  have low : g.v ≤ ∑ i, g.p i * table A i j := g.low j
  simp only [Edge2.pay,eq,mul_sub,sum_sub_distrib,mul_one,g.hp.2]
  linarith

theorem strong [NeZero n] (A : Board n) (bad : value A < 1/2-s) :
    ∃ y, Edge2.Dist y ∧ ∀ i,
      Edge2.pay y (lines (Equiv.refl _) (Equiv.refl _) A i) ≤ 1/2-s := by
  let g := Bandit.Game.make (table A) (by intro i j;unfold table val;split <;> simp)
  refine ⟨g.q,g.hq,fun i => ?_⟩
  have ex : g.v = value A := g.exact
  exact (g.hi i).trans (ex.le.trans bad.le)

#print axioms net
#print axioms weak
#print axioms strong
end
end Matched.Center