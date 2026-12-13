import Batch2Posterior
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Uniform exponential comparison over a finite family on a general
filtration. P t x is the conditional law on paths, not on values. -/
namespace Batch2
open Finset Real
noncomputable section
variable {Ω I H : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {P : ℕ → Ω → Ω → ℝ} {F : ℕ → Ω → H} {T : ℕ}

structure Kernel (μ : Ω → ℝ) (F : ℕ → Ω → H)
    (P : ℕ → Ω → Ω → ℝ) (T : ℕ) : Prop where
  prob : Prob μ
  nested : ∀ u v, u ≤ v → Known (F v) (F u)
  valid : ∀ t < T, ∀ x, Prob (P t x)
  known : ∀ t < T, Known (F t) (P t)
  apply : ∀ t < T, ∀ (f g : Ω → ℝ), Known (F t) g →
    E μ (fun x => g x * f x) = E μ (fun x => g x * E (P t x) f)

theorem exchange {D : Type} [Fintype D] (p : Ω → ℝ) (q : D → ℝ) (f : Ω → D → ℝ) :
    E p (fun x => E q (f x)) = E q (fun y => E p (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem E_range {n : ℕ} (μ : Ω → ℝ) (f : Ω → ℕ → ℝ) :
    E μ (fun x => ∑ i ∈ range n, f x i) = ∑ i ∈ range n, E μ (fun x => f x i) := by
  unfold E
  simp only [mul_sum];rw [sum_comm]

def alpha := 1 - exp (-1)
def score (P : ℕ → Ω → Ω → ℝ) (T : ℕ) (f : ℕ → Ω → ℝ) (x : Ω) :=
  ∑ t ∈ range T, (alpha * E (P t x) (f t) - f t x)

theorem score_mgf (k : Kernel μ F P T) (f : ℕ → Ω → ℝ)
    (adapt : ∀ t < T, Known (F (t+1)) (f t))
    (ind : ∀ t < T, ∀ x, f t x = 0 ∨ f t x = 1) :
    E μ (fun x => exp (score P T f x)) ≤ 1 := by
  have step (t : ℕ) (ht : t < T) :
      E μ (fun x => exp (score P (t+1) f x)) ≤ E μ (fun x => exp (score P t f x)) := by
    let g := fun x => exp (score P t f x + alpha * E (P t x) (f t))
    have hg : Known (F t) g := by
      intro x y he
      have hs : score P t f x = score P t f y := by
        apply sum_congr rfl
        intro i hi
        have e := mem_range.mp hi
        rw [k.known i (by omega) x y (k.nested _ _ e.le x y he),
          adapt i (by omega) x y (k.nested _ _ (by omega) x y he)]
      unfold g
      rw [hs,k.known t ht x y he]
    have eq (x : Ω) : exp (score P (t+1) f x) = g x * (1-alpha*f t x) := by
      have h : score P (t+1) f x = score P t f x + alpha*E (P t x) (f t) + (-f t x) := by
        unfold score;rw [sum_range_succ];ring
      rw [h,Real.exp_add]
      unfold g alpha
      rcases ind t ht x with hx | hx <;> simp only [hx,neg_zero,Real.exp_zero] <;> ring
    simp only [eq]
    rw [k.apply t ht _ g hg]
    apply E_mono k.prob
    intro x
    rw [E_sub,E_const (k.valid t ht x),E_mul]
    unfold g
    let y := alpha * E (P t x) (f t)
    have h : 1-y ≤ exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    rw [← Real.exp_add]
    unfold y
    simp
  have total (t : ℕ) (ht : t ≤ T) : E μ (fun x => exp (score P t f x)) ≤ 1 := by
    induction t with
    | zero => simp [score,E_const k.prob]
    | succ t ih => exact (step t (by omega)).trans (ih (by omega))
  exact total T le_rfl

/-- Jensen for log-sum-exp, directly via the supporting tangent to exp. -/
theorem logsum {J : Type} [Fintype J] [Nonempty J] (hμ : Prob μ)
    (u : J → Ω → ℝ) (mgf : ∀ j, E μ (fun x => exp (u j x)) ≤ 1) :
    ∃ D : Ω → ℝ, (∀ x j, u j x ≤ D x) ∧ E μ D ≤ log (Fintype.card J) := by
  let S (x : Ω) := ∑ j, exp (u j x)
  have pos (x : Ω) : 0 < S x :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  let D (x : Ω) := log (S x)
  refine ⟨D,?_,?_⟩
  · intro x j
    exact (Real.le_log_iff_exp_le (pos x)).mpr
      (single_le_sum (fun k _ => (exp_pos (u k x)).le) (mem_univ j))
  have hS : E μ S ≤ Fintype.card J := by
    unfold S
    rw [E_sum]
    exact (sum_le_sum (s:=univ) (fun j _ => mgf j)).trans_eq (by simp)
  have h : E μ (fun x => exp (E μ D)*(D x-E μ D+1)) ≤ E μ S := by
    apply E_mono hμ
    intro x
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans
    rw [← Real.exp_add,add_sub_cancel,show D x = log (S x) from rfl,exp_log (pos x)]
  rw [E_mul,E_add,E_sub,E_const hμ,E_const hμ,sub_self,zero_add,mul_one] at h
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (h.trans hS)

theorem finite_tests {J : Type} [Fintype J] [Nonempty J] (k : Kernel μ F P T)
    (f : J → ℕ → Ω → ℝ) (adapt : ∀ j t, t < T → Known (F (t+1)) (f j t))
    (ind : ∀ j t, t < T → ∀ x, f j t x = 0 ∨ f j t x = 1) :
    ∃ D : Ω → ℝ, (∀ x j, score P T (f j) x ≤ D x) ∧
      E μ D ≤ log (Fintype.card J) :=
  logsum k.prob _ (fun j => score_mgf k _ (adapt j) (ind j))

#print axioms finite_tests
end
end Batch2

