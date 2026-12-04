import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Appendix F.8, a finite adaptive stage. The private observation at each step
has an arbitrary finite alphabet. The transition probabilities and bad-step
predicate may depend on the full previous history. -/

namespace Capped.BadSteps

open Finset

variable {I : Type*} [Fintype I]

/-- A history is stored in reverse time order. -/
structure Tree (I : Type*) [Fintype I] where
  transition : List I → I → ℝ
  nonneg : ∀ h a, 0 ≤ transition h a
  normalized : ∀ h, ∑ a, transition h a = 1
  bad : List I → I → Bool

/-- The conditional expected payoff of the total count, with n steps left
and k bad steps already recorded. -/
def eval (K : Tree I) : ℕ → List I → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, k, f => f k
  | n + 1, h, k, f => ∑ a, K.transition h a *
        eval K n (a :: h) (k + (K.bad h a).toNat) f

theorem eval_one (K : Tree I) (n : ℕ) (h : List I) (k : ℕ) :
    eval K n h k (fun _ => 1) = 1 := by
  induction n generalizing h k with
  | zero => rfl
  | succ n ih =>
    simpa only [eval, ih, mul_one] using K.normalized h

def Controlled (K : Tree I) : Prop :=
  ∀ h, (∑ a, if K.bad h a = true then K.transition h a else 0) ≤ 1 / 64

theorem moment (K : Tree I) (hc : Controlled K) (n : ℕ) (h : List I) (k : ℕ)
    (f : ℕ → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hf : ∀ j, f j ≤ c * 2^j) :
    eval K n h k f ≤ (c * 2^k) * (65/64)^n := by
  induction n generalizing h k with
  | zero => simpa only [eval, pow_zero, mul_one] using hf k
  | succ n ih =>
    have factor (a : I) : K.transition h a * (2:ℝ)^(K.bad h a).toNat =
        K.transition h a + (if K.bad h a = true then K.transition h a else 0) := by
      cases K.bad h a with
      | false => simp
      | true => simp [mul_two]
    have oneStep : (∑ a, K.transition h a * (2:ℝ)^(K.bad h a).toNat) ≤ 65/64 := by
      simp only [factor, sum_add_distrib, K.normalized]
      linarith [hc h]
    have nonnegative : 0 ≤ (c * 2^k) * (65/64:ℝ)^n := by positivity
    calc
      eval K (n+1) h k f ≤ ∑ a, K.transition h a *
           ((c * 2^(k+(K.bad h a).toNat)) * (65/64)^n) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
          (ih (a :: h) (k+(K.bad h a).toNat)) (K.nonneg h a))
      _ = ((c * 2^k) * (65/64)^n) *
          ∑ a, K.transition h a * (2:ℝ)^(K.bad h a).toNat := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [pow_add]
        ring
      _ ≤ ((c * 2^k) * (65/64)^n) * (65/64) := by
        exact mul_le_mul_of_nonneg_left oneStep nonnegative
      _ = (c * 2^k) * (65/64)^(n+1) := by ring

/-- A uniform exponential tail for at least one eighth of the stage.
No step-independence assumption occurs. -/
theorem stage_tail (K : Tree I) (hc : Controlled K) (T : ℕ) (history : List I) :
    eval K T history 0 (fun b => if T ≤ 8*b then 1 else 0) ≤ (975/1024:ℝ)^T := by
  let d : ℝ := 16/15
  have d1 : 1 ≤ d := by norm_num [d]
  have dpos : 0 < d := by norm_num [d]
  have d8 : d^8 ≤ 2 := by norm_num [d]
  have h (k : ℕ) : (if T ≤ 8*k then (1:ℝ) else 0) ≤ (d^T)⁻¹ * 2^k := by
    split_ifs with hk
    · have hk' : d^T ≤ d^(8*k) := pow_le_pow_right₀ d1 hk
      rw [pow_mul] at hk'
      have hn := hk'.trans (pow_le_pow_left₀ (by positivity) d8 k)
      rw [inv_mul_eq_div]
      exact (one_le_div (pow_pos dpos T)).2 hn
    · positivity
  have hv := moment K hc T history 0 _ (d^T)⁻¹ (by positivity) h
  simp only [pow_zero, mul_one] at hv
  convert hv using 1
  rw [← inv_pow, ← mul_pow]
  norm_num [d]

/-- The last averaging contradiction in the stage. Bad and entropy-crossing
steps may overlap; unclassified steps can be included in either count. -/
theorem stage_contradiction {T bad crossed good η err : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hb : bad ≤ T/8) (hx : crossed ≤ T/4)
    (hcover : T ≤ bad + crossed + good)
    (hgood : good * η ≤ err) (hacc : err ≤ η * T/4) : False := by
  have hg : 5*T/8 ≤ good := by linarith
  have hscale := mul_le_mul_of_nonneg_right hg hη.le
  nlinarith [mul_pos hη hT]

#print axioms eval_one
#print axioms stage_tail
#print axioms stage_contradiction

end Capped.BadSteps
