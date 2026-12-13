import J5Finite

namespace Matched.Center
open Finset Real
open scoped Classical
noncomputable section

variable {κ : Type} [Fintype κ]

private theorem tiltLine {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (e : Prop) (t : ℝ) :
    p*(t*flag e) ≤ p*(log p - log q) + q*(exp t*flag e) + (q-p) := by
  have h := add_one_le_exp (t*flag e - log p + log q)
  rw [exp_add,exp_sub,exp_log hp,exp_log hq] at h
  have a := mul_le_mul_of_nonneg_right h hp.le
  rw [show exp (t*flag e)/p*q*p = exp (t*flag e)*q by field_simp] at a
  by_cases he : e
  · rw [flag_yes he] at a ⊢
    rw [mul_one] at a
    linarith
  rw [flag_no he] at a ⊢
  rw [mul_zero,exp_zero] at a
  linarith

private theorem tiltEvent (p q : Law κ) (hp : ∀ i, 0 < p.wt i)
    (hq : ∀ i, 0 < q.wt i) (E : κ → Prop) (t : ℝ) :
    t * p.E (fun i => flag (E i)) ≤
      p.E (fun i => log (p.wt i) - log (q.wt i)) + exp t * q.E (fun i => flag (E i)) := by
  have a := sum_le_sum (s:=univ) (fun i _ => tiltLine (hp i) (hq i) (E i) t)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,p.norm,q.norm,sub_self,add_zero] at a
  rw [← Law.smul,← Law.smul q]
  exact a

private theorem tiltAtom {p q : ℝ} (hp : 0 < p) (hq : 1/4 ≤ q) :
    p*(log p - log q) ≤ (p-q) + 4*(p-q)^2 := by
  have hq' : 0 < q := by linarith
  rw [← log_div hp.ne' hq'.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq')) hp.le).trans ?_
  apply le_of_mul_le_mul_right _ hq'
  rw [show p*(p/q-1)*q = p*(p-q) by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (p-q))]

private theorem tiltBit {p q : ℝ} (hp : 1/4 ≤ p ∧ p ≤ 3/4)
    (hq : 1/4 ≤ q ∧ q ≤ 3/4) :
    (coin p).E (fun a => log ((coin p).wt a) - log ((coin q).wt a)) ≤ 8*(p-q)^2 := by
  have lp : 0 ≤ p := by linarith [hp.1]
  have up : p ≤ 1 := by linarith [hp.2]
  have lq : 0 ≤ q := by linarith [hq.1]
  have uq : q ≤ 1 := by linarith [hq.2]
  rw [coin_e lp up]
  simp [coin,min_eq_right up,min_eq_right uq,max_eq_right lp,max_eq_right lq]
  linarith only [tiltAtom (by linarith [hp.1] : 0 < p) hq.1,
    tiltAtom (by linarith [hp.2] : 0 < 1-p) (by linarith [hq.2] : 1/4 ≤ 1-q)]

variable [DecidableEq κ]

private theorem tiltProduct (p : κ → ℝ) (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4)
    (A : κ → Bool) :
    0 < (Law.joint (fun i => coin (p i))).wt A ∧
    log ((Law.joint (fun i => coin (p i))).wt A) = ∑ i, log ((coin (p i)).wt (A i)) := by
  have pos (i : κ) (_ : i ∈ univ) : 0 < (coin (p i)).wt (A i) := by
    have h : 0 ≤ p i := by linarith [(hp i).1]
    have h' : p i ≤ 1 := by linarith [(hp i).2]
    simp only [coin,min_eq_right h',max_eq_right h]
    split <;> linarith [(hp i).1,(hp i).2]
  exact ⟨prod_pos pos,log_prod (fun i hi => (pos i hi).ne')⟩

/-- Change of measure for an arbitrary event on independent Bernoulli bits. -/
theorem tiltTransfer (p q : κ → ℝ)
    (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) (hq : ∀ i, 1/4 ≤ q i ∧ q i ≤ 3/4)
    (E : (κ → Bool) → Prop) (t : ℝ) :
    t * (Law.joint (fun i => coin (p i))).E (fun A => flag (E A)) ≤
      8*(∑ i, (p i-q i)^2) + exp t * (Law.joint (fun i => coin (q i))).E (fun A => flag (E A)) := by
  refine (tiltEvent _ _ (fun A => (tiltProduct p hp A).1)
    (fun A => (tiltProduct q hq A).1) E t).trans (add_le_add ?_ le_rfl)
  simp only [fun A => (tiltProduct p hp A).2,fun A => (tiltProduct q hq A).2,←sum_sub_distrib]
  rw [Law.sumE (Law.joint (fun i => coin (p i))) (fun i A =>
    log ((coin (p i)).wt (A i)) - log ((coin (q i)).wt (A i))),mul_sum]
  apply sum_le_sum
  intro i _
  rw [Law.fresh _ i]
  simp only [Function.update_self,Law.const]
  exact tiltBit (hp i) (hq i)

#print axioms tiltTransfer
end
end Matched.Center
