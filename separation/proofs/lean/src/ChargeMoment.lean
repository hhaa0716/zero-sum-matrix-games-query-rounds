import PriDefs
import BaseT

/-! Transfer an adaptively chosen read count to an independent row draw
only for amplitudes outside the central interval. This keeps the squared
Hellinger error proportional to the fourth tail moment. -/

namespace Matched.Center
open Finset Real
noncomputable section

variable {ι : Type} [Fintype ι] {n L : ℕ} {s r θ x B : ℝ}

theorem charge_moment (P : Prior ι L s r θ x) (p : Law ι)
    (hp : p = P.weak ∨ p = P.strong) (hw : 10^16 ≤ x) (hB : 0 ≤ B)
    (T : ι → ℝ) (hn : ∀ k, 0 ≤ T k)
    (cmp : ∀ k j, T k ≤ 2*T j + 4*n*(P.b k-P.b j)^2*B) :
    p.E (fun k => (P.b k)^2*T k) ≤
      258*s^2*p.E T + 8*n*B*(s^4/x^4+(s^2/x^4)*(10^4*s^2)) := by
  let a (k : ι) := if 16*s < |P.b k| then P.b k^2 else 0
  let d (k : ι) := if 16*s < |P.b k| then P.b k^4 else 0
  let M := 10^4*s^2
  have t0 : 0 ≤ p.E T := (p.const 0).ge.trans (p.mono hn)
  have m0 : 0 ≤ M := by unfold M; positivity
  have W : 0 ≤ 8*(n:ℝ)*B := by positivity
  have avg (k : ι) : T k ≤ 2*p.E T + 8*n*B*((P.b k)^2+M) := by
    calc
      T k = p.E (fun _ => T k) := (p.const _).symm
      _ ≤ p.E (fun j => 2*T j + 8*n*B*((P.b k)^2+(P.b j)^2)) := by
        apply p.mono
        intro j
        refine (cmp k j).trans (add_le_add le_rfl ?_)
        linarith only [mul_nonneg W (sq_nonneg (P.b k + P.b j))]
      _ ≤ _ := by
        rw [Law.add,Law.smul,Law.smul,Law.add,Law.const]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (P.second p hp)) W)
  have point (k : ι) : (P.b k)^2*T k ≤
      256*s^2*T k + (2*p.E T)*a k + 8*n*B*(d k + M*a k) := by
    by_cases h : 16*s < |P.b k|
    · simp only [a,d,if_pos h]
      linarith only [mul_le_mul_of_nonneg_left (avg k) (sq_nonneg (P.b k)),
        mul_nonneg (show 0 ≤ 256*s^2 by positivity) (hn k)]
    · simp only [a,d,if_neg h,mul_zero,add_zero]
      apply mul_le_mul_of_nonneg_right _ (hn k)
      have e := pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp h) 2
      rw [sq_abs] at e
      linarith
  have ta : p.E a ≤ s^2/x^4 := P.tail2 p hp
  have t1 : p.E a ≤ s^2 := by
    refine ta.trans (div_le_self (sq_nonneg _) ?_)
    exact one_le_pow₀ (by linarith : 1 ≤ x)
  have td : p.E d ≤ s^4/x^4 := P.tail4 p hp
  refine (p.mono point).trans ?_
  rw [Law.add,Law.add,Law.smul,Law.smul,Law.smul,Law.add,Law.smul]
  rw [mul_comm (s^2/x^4) (10^4*s^2)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add td
    (mul_le_mul_of_nonneg_left ta m0)) W)
  linarith only [mul_le_mul_of_nonneg_left t1 t0]

#print axioms charge_moment
end
end Matched.Center
