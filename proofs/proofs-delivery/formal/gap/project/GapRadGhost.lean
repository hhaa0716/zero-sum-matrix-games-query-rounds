import GapRadSign

/-! Finite iid symmetrization with arbitrary sampling weights and a finite class of tests.
The potentials concern sums of scores, before division by the sample size. -/
noncomputable section

open scoped BigOperators
namespace Paper01.GapRadGhost

open Paper01.GapRadSign (maximum le_maximum meanMax)

variable {X T : Type*} [Fintype X] [Fintype T] [Nonempty T]

/-- Finite scalar expectation, with the probability conditions specified in the theorems. -/
def expect {X : Type*} [Fintype X] (p f : X → ℝ) : ℝ := ∑ x, p x * f x

private theorem expect_mono (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) {f h : X → ℝ}
    (hh : ∀ x, f x ≤ h x) : expect p f ≤ expect p h :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (hp x)

private theorem expect_add (p f h : X → ℝ) :
    expect p (fun x => f x + h x) = expect p f + expect p h := by
  simp [expect, mul_add, Finset.sum_add_distrib]

private theorem expect_const (p : X → ℝ) (h1 : ∑ x, p x = 1) (c : ℝ) :
    expect p (fun _ => c) = c := by simp [expect, ← Finset.sum_mul, h1]

private theorem expect_mid (p f h : X → ℝ) :
    expect p (fun x => (f x + h x) / 2) = (expect p f + expect p h) / 2 := by
  simp only [expect, mul_div_assoc', mul_add, ← Finset.sum_div, Finset.sum_add_distrib]

private theorem expect_comm (p : X → ℝ) (f : X → X → ℝ) :
    expect p (fun x => expect p (fun y => f x y)) =
      expect p (fun y => expect p (fun x => f x y)) := by
  unfold expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

def mu (p : X → ℝ) (g : X → T → ℝ) : T → ℝ := fun t => expect p (fun x => g x t)

/-- Expected maximum of the centered sum, including an arbitrary deterministic offset. -/
def centered (p : X → ℝ) (g : X → T → ℝ) : ℕ → (T → ℝ) → ℝ
  | 0, a => maximum a
  | k + 1, a => expect p (fun x => centered p g k (a + mu p g - g x))

/-- Expected maximum with independent iid draws and independent fair signs. -/
def signed (p : X → ℝ) (g : X → T → ℝ) : ℕ → (T → ℝ) → ℝ
  | 0, a => maximum a
  | k + 1, a =>
    (expect p (fun x => signed p g k (a + g x)) +
      expect p (fun x => signed p g k (a - g x))) / 2

private theorem top_jensen (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (a : T → ℝ) :
    maximum (a + mu p g) ≤ expect p (fun x => maximum (a + g x)) := by
  apply Finset.sup'_le
  intro t _
  have h := expect_mono p hp (f := fun x => a t + g x t) (h := fun x => maximum (a + g x))
    (fun x => le_maximum (a + g x) t)
  simpa only [expect_add, expect_const p h1, Pi.add_apply, mu] using h

private theorem signed_jensen (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (k : ℕ) (a : T → ℝ) :
    signed p g k (a + mu p g) ≤ expect p (fun x => signed p g k (a + g x)) := by
  induction k generalizing a with
  | zero => exact top_jensen p hp h1 g a
  | succ k ih =>
    let P := fun x y => signed p g k ((a + g x) + g y)
    let M := fun x y => signed p g k ((a + g x) - g y)
    have hp' (y : X) : signed p g k ((a + mu p g) + g y) ≤
        expect p (fun x => P x y) := by
      simpa only [P, add_right_comm] using ih (a + g y)
    have hm' (y : X) : signed p g k ((a + mu p g) - g y) ≤
        expect p (fun x => M x y) := by
      simpa only [M, sub_add_eq_add_sub] using ih (a - g y)
    have hp'' := expect_mono p hp hp'
    have hm'' := expect_mono p hp hm'
    rw [← expect_comm p P] at hp''
    rw [← expect_comm p M] at hm''
    simp only [signed, expect_mid]
    exact div_le_div_of_nonneg_right (add_le_add hp'' hm'') (by norm_num)

/-- Offset form of iid symmetrization. The symmetric split keeps both independent
sign expectations even when the score class is not closed under negation. -/
theorem centered_le_signed_pair (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (k : ℕ) (a b : T → ℝ) :
    centered p g k (a + b) ≤ signed p g k a + signed p g k b := by
  induction k generalizing a b with
  | zero =>
    apply Finset.sup'_le Finset.univ_nonempty (a + b)
    intro t _
    exact add_le_add (le_maximum a t) (le_maximum b t)
  | succ k ih =>
    have branch (a b : T → ℝ) : centered p g (k + 1) (a + b) ≤
        expect p (fun x => signed p g k (a + g x)) +
        expect p (fun x => signed p g k (b - g x)) := by
      have h (x : X) : centered p g k ((a + b) + mu p g - g x) ≤
          signed p g k (a + mu p g) + signed p g k (b - g x) := by
        convert ih (a + mu p g) (b - g x) using 2
        abel
      have hx := expect_mono p hp h
      rw [expect_add, expect_const p h1] at hx
      exact hx.trans (add_le_add (signed_jensen p hp h1 g k a) le_rfl)
    have hab := branch a b
    have hba := branch b a
    rw [add_comm b a] at hba
    simp only [signed]
    linarith

/-- The expected supremum of the centered iid score sum is at most twice the expected
Rademacher supremum of the iid sample. -/
theorem symmetrization (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (k : ℕ) :
    centered p g k 0 ≤ 2 * signed p g k 0 := by
  simpa [two_mul] using centered_le_signed_pair p hp h1 g k 0 0

/-- Expectation against the law of the ordered list of k iid draws. -/
def iid (p : X → ℝ) : ℕ → (List X → ℝ) → ℝ
  | 0, h => h []
  | k + 1, h => expect p (fun x => iid p k (fun xs => h (x :: xs)))

private theorem iid_mid (p : X → ℝ) (k : ℕ) (f h : List X → ℝ) :
    iid p k (fun xs => (f xs + h xs) / 2) = (iid p k f + iid p k h) / 2 := by
  induction k generalizing f h with
  | zero => rfl
  | succ k ih => simp only [iid, ih, expect_mid]

theorem signed_eq_iid (p : X → ℝ) (g : X → T → ℝ) (k : ℕ) (a : T → ℝ) :
    signed p g k a = iid p k (fun xs => meanMax (xs.map g) a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [signed, ih, iid, List.map_cons, meanMax, iid_mid, expect_mid]

theorem centered_eq_iid (p : X → ℝ) (g : X → T → ℝ) (k : ℕ) (a : T → ℝ) :
    centered p g k a = iid p k
      (fun xs => maximum (a + (xs.map (fun x => mu p g - g x)).sum)) := by
  induction k generalizing a with
  | zero => simp [centered, iid]
  | succ k ih =>
    simp only [centered, iid, ih, List.map_cons, List.sum_cons]
    congr 1
    funext x
    congr 1
    funext xs
    congr 1
    abel

/-- Symmetrization stated directly in terms of the sample lists and their conditional
fair-sign averages. Replacing the class g by its negative covers the opposite tail. -/
theorem iid_symmetrization (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (k : ℕ) :
    iid p k (fun xs => maximum ((xs.map (fun x => mu p g - g x)).sum)) ≤
      2 * iid p k (fun xs => meanMax (xs.map g) 0) := by
  simpa only [centered_eq_iid, signed_eq_iid, zero_add] using symmetrization p hp h1 g k

#print axioms iid_symmetrization

end Paper01.GapRadGhost
