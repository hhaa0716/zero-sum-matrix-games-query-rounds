import V2Tree
import V2Priors
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Matched
open Real Finset
open scoped Classical
noncomputable section
variable {α ι : Type} [Fintype α] [Fintype ι]

def flag (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem flag_yes {P : Prop} (h : P) : flag P = 1 := if_pos h
@[simp] theorem flag_no {P : Prop} (h : ¬P) : flag P = 0 := if_neg h
theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag;split <;> simp

theorem Law.mono_on (p : Law α) {f g : α → ℝ}
    (h : ∀ a, 0 < p.wt a → f a ≤ g a) : p.E f ≤ p.E g := by
  apply sum_le_sum
  intro a _
  rcases (p.nn a).eq_or_lt with ha|ha
  · rw [← ha];simp
  · exact mul_le_mul_of_nonneg_left (h a ha) ha.le

theorem Law.sumE (p : Law α) (f : ι → α → ℝ) :
    p.E (fun a => ∑ i, f i a) = ∑ i, p.E (f i) := by
  simp only [E,Finset.mul_sum];rw [sum_comm]

theorem Law.union (p : Law α) (P : ι → α → Prop)
    {R : ℝ} (h : ∀ i, p.E (fun a => flag (P i a)) ≤ R) :
    p.E (fun a => flag (∃ i, P i a)) ≤ Fintype.card ι * R := by
  have hh (a : α) : flag (∃ i, P i a) ≤ ∑ i, flag (P i a) := by
    by_cases e : ∃ i, P i a
    · rw [flag_yes e]
      obtain ⟨i,hi⟩ := e
      exact (flag_yes hi).symm.le.trans
        (single_le_sum (f:=fun j => flag (P j a)) (fun _ _ => flag_nn _) (mem_univ i))
    · rw [flag_no e]; exact sum_nonneg fun _ _ => flag_nn _
  refine (p.mono hh).trans ?_
  rw [p.sumE (fun i a => flag (P i a))]
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

theorem elementary {x : ℝ} (hx : x ≤ 1/2) : exp x ≤ 1+x+2*x^2 := by
  have h := Real.add_one_le_exp (-x)
  have t := mul_le_mul_of_nonneg_left h (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at t
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

/-- One-sided MGF at scale s/4 for a bounded, unfavorable increment.
The centering is performed before the exponential estimate. -/
theorem mgf (p : Law α) (f : α → ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ a, |f a| ≤ 1) (hf : p.E f ≤ -s) :
    p.E (fun a => exp (s/4*f a)) ≤ exp (-(s^2/8)) := by
  have e (a : α) : exp (s/4*f a) ≤ (1+s^2/8) + (s/4)*f a := by
    have h := hb a
    have hh : (f a)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    have hx : s/4*f a ≤ 1/2 := by nlinarith [(abs_le.mp h).2]
    apply (elementary hx).trans
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg s)]
  apply (p.mono e).trans
  rw [Law.add,Law.const,Law.smul]
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith [mul_le_mul_of_nonneg_left hf hs.le]

def val (b : Bool) : ℝ := if b then 1 else 0
theorem upperBit {p s d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (hd1 : d ≤ 1) (low : p ≤ d-s) :
    (coin p).E (fun b => exp (s/4*(val b-d))) ≤ exp (-(s^2/8)) := by
  apply mgf _ (fun b => val b-d) hs hs1
  · intro b;cases b <;> simp [val,abs_le] <;> constructor <;> linarith
  · rw [coin_e hp hp'];simp [val];nlinarith

theorem lowerBit {s d : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hd : 0 ≤ d) (high : d+s ≤ 1/2) :
    (coin (1/2)).E (fun b => exp (s/4*(d-val b))) ≤ exp (-(s^2/8)) := by
  apply mgf _ (fun b => d-val b) hs hs1
  · intro b;cases b <;> simp [val,abs_le] <;> constructor <;> linarith
  · rw [coin_e (by norm_num) (by norm_num)];simp [val];linarith

def tilt (s : ℝ) (P : Prop) := if P then exp (-(s^2/8)) else 1

theorem thinning (p : Law α) (P : α → Prop) {s ρ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (mark : ρ ≤ p.E (fun a => flag (P a))) :
    p.E (fun a => tilt s (P a)) ≤ exp (-(ρ*s^2/16)) := by
  have tiny : exp (-(s^2/8)) ≤ 1-s^2/16 := by
    apply (elementary (by nlinarith : -(s^2/8) ≤ 1/2)).trans
    nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ 1 by nlinarith) (sq_nonneg s)]
  have point (a : α) : tilt s (P a) ≤ 1 + (-(s^2/16))*flag (P a) := by
    by_cases e : P a
    · rw [flag_yes e,tilt,if_pos e];linarith
    · rw [flag_no e,tilt,if_neg e];simp
  apply (p.mono point).trans
  rw [Law.add,Law.const,Law.smul]
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith [mul_le_mul_of_nonneg_left mark (sq_nonneg s)]

theorem random_support {n : ℕ} (p : Law α) (P : α → Prop) {s ρ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (mark : ρ ≤ p.E (fun a => flag (P a))) :
    (Law.joint (fun _ : Fin n => p)).E (fun a => ∏ i, tilt s (P (a i))) ≤
      exp (-(n*ρ*s^2/16)) := by
  rw [Law.independent (fun _ : Fin n => p) (fun _ b => tilt s (P b))]
  simp only [prod_const,card_univ,Fintype.card_fin]
  have hp : 0 ≤ p.E (fun a => tilt s (P a)) := by
    apply sum_nonneg;intro a _
    apply mul_nonneg (p.nn _)
    dsimp only [tilt];split <;> positivity
  apply (pow_le_pow_left₀ hp (thinning p P hs hs1 mark) n).trans_eq
  rw [← Real.exp_nat_mul];congr 1;ring

#print axioms mgf
#print axioms random_support
end
end Matched

