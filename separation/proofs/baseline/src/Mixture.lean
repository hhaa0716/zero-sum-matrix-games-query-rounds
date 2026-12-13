import ComplexBound

/-! Section 6. Cancellation against finite priors and the single-row
transcript bound. The two prior supports can be joined by padding with
zero weights. No independence between the terminal column weights is used. -/
namespace Unified.Mixture
open Finset Unified.ComplexBound
noncomputable section

variable {ι τ κ : Type*} (X : Finset κ) (b p q : κ → ℝ) (L : ℕ)

private theorem average_error (f g : ℝ → ℝ) {E : ℝ} (hp : ∀ x ∈ X, 0 ≤ p x)
    (mp : ∑ x ∈ X, p x = 1) (e : ∀ x ∈ X, |f (b x) - g (b x)| ≤ E) :
    |(∑ x ∈ X, p x * f (b x)) - ∑ x ∈ X, p x * g (b x)| ≤ E := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x ∈ X, p x * E := by
      apply sum_le_sum
      intro x hx
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp x hx)]
      exact mul_le_mul_of_nonneg_left (e x hx) (hp x hx)
    _ = E := by rw [← sum_mul, mp, one_mul]

private theorem expand (u : ℕ → ℝ) :
    (∑ x ∈ X, p x * ∑ k ∈ range (L+1), u k * (b x)^k) =
      ∑ k ∈ range (L+1), u k * ∑ x ∈ X, p x * (b x)^k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun k _ => sum_congr rfl (fun x _ => by ring))

/-- A single uniformly approximating polynomial cancels in the two mixtures. -/
theorem cancel (f : ℝ → ℝ) (hp : ∀ x ∈ X, 0 ≤ p x) (hq : ∀ x ∈ X, 0 ≤ q x)
    (mp : ∑ x ∈ X, p x = 1) (mq : ∑ x ∈ X, q x = 1)
    (mom : ∀ k ≤ L, ∑ x ∈ X, p x * (b x)^k = ∑ x ∈ X, q x * (b x)^k)
    {E : ℝ} (approx : ∃ u : ℕ → ℝ, ∀ x ∈ X,
      |f (b x) - ∑ k ∈ range (L+1), u k * (b x)^k| ≤ E) :
    |(∑ x ∈ X, p x * f (b x)) - ∑ x ∈ X, q x * f (b x)| ≤ 2*E := by
  obtain ⟨u,hu⟩ := approx
  let g := fun z : ℝ => ∑ k ∈ range (L+1), u k * z^k
  have his : (∑ x ∈ X, p x * g (b x)) = ∑ x ∈ X, q x * g (b x) := by
    unfold g
    rw [expand, expand]
    exact sum_congr rfl (fun k hk => congrArg (u k * ·) (mom k (Nat.le_of_lt_succ (mem_range.mp hk))))
  have a := average_error X b p f g hp mp hu
  have d := average_error X b q f g hq mq hu
  rw [his] at a
  exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp d).2],
    by linarith [(abs_le.mp a).2,(abs_le.mp d).1]⟩

/-- For fixed remaining row parameters and tape, m t denotes the reference
mass P₀(t). The mass at parameter y is m t times the likelihood ratio.
The two weighted endpoint bounds are the analytic inputs to this step. -/
theorem row_l1 (T : Finset τ) (S : τ → Finset ι) (c : τ → ι → ℝ) (m A : τ → ℝ)
    {r n : ℝ} (hr : 0 < r) (hr' : r ≤ 1/3)
    (hb : ∀ x ∈ X, |b x| ≤ r/2)
    (hp : ∀ x ∈ X, 0 ≤ p x) (hq : ∀ x ∈ X, 0 ≤ q x)
    (mp : ∑ x ∈ X, p x = 1) (mq : ∑ x ∈ X, q x = 1)
    (mom : ∀ k ≤ L, ∑ x ∈ X, p x * (b x)^k = ∑ x ∈ X, q x * (b x)^k)
    (hm : ∀ t ∈ T, 0 ≤ m t)
    (hc : ∀ t ∈ T, ∀ j ∈ S t, |c t j| ≤ 1)
    (hA : ∀ t ∈ T, (∑ j ∈ S t, (c t j)^2) ≤ A t)
    (plus : (∑ t ∈ T, m t * endpoint (S t) (c t) r * Real.exp (2*r^2*A t)) ≤ n)
    (minus : (∑ t ∈ T, m t * endpoint (S t) (c t) (-r) * Real.exp (2*r^2*A t)) ≤ n) :
    (∑ t ∈ T, |(∑ x ∈ X, p x * (m t * endpoint (S t) (c t) (b x))) -
                ∑ x ∈ X, q x * (m t * endpoint (S t) (c t) (b x))|) ≤
      4*n*(1/2:ℝ)^L := by
  let w (z : ℝ) (t : τ) := m t * endpoint (S t) (c t) z * Real.exp (2*r^2*A t)
  have split (t : τ) (u : κ → ℝ) :
      (∑ x ∈ X, u x * (m t * endpoint (S t) (c t) (b x))) =
        m t * ∑ x ∈ X, u x * endpoint (S t) (c t) (b x) := by
    rw [mul_sum]
    exact sum_congr rfl (fun x _ => by ring)
  calc
    _ ≤ ∑ t ∈ T, 2*(1/2:ℝ)^L * (w r t + w (-r) t) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨u,hu⟩ := real_tail (S t) (c t) hr hr' (hc t ht) (hA t ht) L
      have h := cancel X b p q L (endpoint (S t) (c t)) hp hq mp mq mom
        ⟨u,fun x hx => hu (b x) (hb x hx)⟩
      rw [split t p, split t q, ← mul_sub, abs_mul, abs_of_nonneg (hm t ht)]
      exact (mul_le_mul_of_nonneg_left h (hm t ht)).trans (by unfold w; exact le_of_eq (by ring))
    _ ≤ 4*n*(1/2:ℝ)^L := by
      rw [← mul_sum, sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add plus minus)
        (show 0 ≤ 2*(1/2:ℝ)^L by positivity)).trans (le_of_eq (by ring))

#print axioms cancel
#print axioms row_l1

/-- Averaging over a common finite distribution of untouched row parameters
preserves a uniform bound for a pair of transcript laws. -/
theorem average_l1 (T : Finset τ) (f g : κ → τ → ℝ) {B : ℝ}
    (hp : ∀ x ∈ X, 0 ≤ p x) (mp : ∑ x ∈ X, p x = 1)
    (h : ∀ x ∈ X, (∑ t ∈ T, |f x t - g x t|) ≤ B) :
    (∑ t ∈ T, |(∑ x ∈ X, p x * f x t) - ∑ x ∈ X, p x * g x t|) ≤ B := by
  calc
    _ ≤ ∑ t ∈ T, ∑ x ∈ X, p x * |f x t - g x t| := by
      apply sum_le_sum
      intro t _
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro x hx
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp x hx)]
    _ ≤ ∑ x ∈ X, p x * B := by
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h x hx) (hp x hx)
    _ = B := by rw [← sum_mul, mp, one_mul]

/-- The finite row-replacement argument. Each adjacent pair must first
satisfy the one-row bound after averaging the common parameters. -/
theorem hybrid_l1 (T : Finset τ) (N : ℕ) (P : ℕ → τ → ℝ)
    (h : ∀ i < N, (∑ t ∈ T, |P i t - P (i+1) t|) ≤ 4*N*(1/2:ℝ)^L) :
    (∑ t ∈ T, |P 0 t - P N t|) ≤ 4*(N:ℝ)^2*(1/2:ℝ)^L := by
  have est (k : ℕ) (hk : k ≤ N) :
      (∑ t ∈ T, |P 0 t - P k t|) ≤ (k:ℝ) * (4*N*(1/2:ℝ)^L) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ ∑ t ∈ T, (|P 0 t - P k t| + |P k t - P (k+1) t|) :=
          sum_le_sum (fun t _ => abs_sub_le _ _ _)
        _ ≤ _ := by
          rw [sum_add_distrib, Nat.cast_succ, add_mul, one_mul]
          exact add_le_add (ih (by omega)) (h k hk)
  exact (est N le_rfl).trans (le_of_eq (by ring))

#print axioms average_l1
#print axioms hybrid_l1
end
end Unified.Mixture

