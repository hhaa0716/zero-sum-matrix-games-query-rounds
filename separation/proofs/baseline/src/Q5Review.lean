import Q5Check

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

variable {b L z P : ℝ} {ℓ : ℕ}
def batchLoss (c : ℝ) (ℓ : ℕ) := 1024*c*ℓ^2
theorem batch_nn (hc : 0≤c) (ℓ : ℕ) : 0 ≤ batchLoss c ℓ := by unfold batchLoss;positivity

def inspect (z : ℝ) (ℓ : ℕ) (F : I → Cell n) (i : Label n)
    (a : Grid n J) (u : Fin k → I) :=
  1/2 < ℓ*Batch2.empirical (bag u) (fun j => score (board a) (F j) i)-z

theorem read_batch (F : I → Cell n) (i : Label n) (u : Fin k → I) :
    ∃ A : Plan n J 1 ℝ, (∀ a,(paid A.ask a 1:ℝ) ≤ k) ∧
      ∀ a,A.out a = Batch2.empirical (bag u) (fun j => score (board a) (F j) i) := by
  let D := visited (F ∘ u) {i}
  have size : D.card ≤ k := (visited_card _ _).trans (by simp)
  refine ⟨Plan.one D (fun a => Batch2.empirical (bag u)
    (fun j => score (board a) (F j) i)) ?_,?_,fun _ => rfl⟩
  · intro a b h
    rw [emp_eq,emp_eq]
    exact congrArg (· / (k:ℝ)) (sum_congr rfl
      (fun t _ => score_eq (F ∘ u) h (mem_singleton_self i) t))
  intro a
  simpa [Plan.one,paid] using size

theorem inspect_one [Fintype I] {p : I → ℝ} (hp : Prob p) (hc : 0≤c) (hl : 0<ℓ)
    (hb : 1≤b) (z : ℝ) (F : I → Cell n) (i : Label n)
    {u : Grid n J → ℝ} {v : Grid n J → Bool → ℝ}
    (h : ∀ a,E (tuple (stride ℓ b) p) (fun d => v a (decide (inspect z ℓ F i a d))) +
      batchLoss c ℓ*b/4 ≤ u a) : Aim 1 c u v := by
  choose A size out using fun d : Fin (stride ℓ b) → I => read_batch (J:=J) F i d
  let P (d) : Plan n J 1 Bool :=
    ⟨(A d).ask,fun a => decide (1/2 < ℓ*(A d).out a-z),(A d).step,
      fun a b e => by rw [(A d).obs a b e]⟩
  have prob := iid_prob hp (stride ℓ b)
  apply Aim.random prob P
  intro a
  apply le_trans _ (h a)
  rw [E_add]
  apply add_le_add
  · apply le_of_eq
    apply congrArg (E (tuple (stride ℓ b) p))
    funext d
    apply congrArg (v a)
    apply decide_eq_decide.mpr
    simp only [out,inspect]
  apply le_trans _ (E_const prob (batchLoss c ℓ*b/4)).le
  apply E_mono prob
  intro d
  apply (mul_le_mul_of_nonneg_left ((size d a).trans (stride_hi hl hb)) hc).trans
  unfold batchLoss
  linarith only [mul_nonneg hc (show 0 ≤ (ℓ:ℝ)^2*b by
    have : 0<b := by linarith
    positivity)]

theorem review [Fintype I] {p : I → ℝ} (hp : Prob p) (hc : 0≤c) (hl : 0<ℓ)
    (hb : 1≤b) (hL : b≤L) (z : ℝ) (F : I → Cell n) (i : Label n)
    (hJ : 0<J) (Q : Grid n J → ℝ) (pp : 0≤P) (qq : ∀ a,0 ≤ Q a)
    (G : Grid n J → ℝ)
    (defG : ∀ a, G a = ℓ*E p (fun j => score (board a) (F j) i)-z)
    (steps : (L≤2*b ∧ 0<k) ∨ RoundBudget.star L+1 < RoundBudget.star b + k) :
    Aim k c (fun a => allowance (G a) P (Q a) (batchLoss c ℓ) b L)
      (fun a => fee (G a) P (Q a)) := by
  induction k generalizing b with
  | zero => have := RoundBudget.star_mono hL;omega
  | succ k ih =>
    rw [add_comm k]
    have next (a : Grid n J) (s : ℝ) (hs : 1≤s) :=
      test_tails hp (fun j => score_ok hJ a (F j) i) hl hs z
    by_cases high : L ≤ 2*b
    · let v := fun a => fee (G a) P (Q a)
      have one : Aim 1 c (fun a => allowance (G a) P (Q a) (batchLoss c ℓ) b L) v := by
        apply inspect_one hp hc hl (hb.trans hL) z F i
        intro a
        obtain ⟨l,u⟩ := next a L (hb.trans hL)
        rw [←defG a] at l u
        exact last_fee (iid_prob hp _) pp (qq a) (batch_nn hc _) hL high
          (inspect z ℓ F i a) l u
      exact one.bind (fun x => Aim.pure x (fun _ => le_rfl))
    let s := min L (exp b)
    let v := fun a (y : Bool) => if y then
      allowance (G a) P (Q a) (batchLoss c ℓ) s L else fee (G a) P (Q a) false
    have one : Aim 1 c (fun a => allowance (G a) P (Q a) (batchLoss c ℓ) b L) v := by
      apply inspect_one hp hc hl hb z F i
      intro a
      obtain ⟨l,u⟩ := next a b hb
      rw [←defG a] at l u
      exact early_fee (iid_prob hp _) pp (qq a) (batch_nn hc _) hb (lt_of_not_ge high)
        (inspect z ℓ F i a) l u
    apply one.bind
    rintro (_|_)
    · exact Aim.pure false (fun _ => le_rfl)
    have cap : s ≤ L := min_le_left _ _
    have bs : 1≤s := le_min (hb.trans hL) (by linarith [add_one_le_exp b])
    have lg := RoundBudget.star_mono hL
    have steps' := steps.resolve_left (fun y => high y.1)
    apply ih bs cap
    by_cases yes : L ≤ exp b
    · left
      rw [show s=L from min_eq_left yes]
      exact ⟨by linarith,by omega⟩
    right
    rw [show s=exp b from min_eq_right (le_of_not_ge yes), RoundBudget.star_exp hb]
    omega

#print axioms review
end
end Review

