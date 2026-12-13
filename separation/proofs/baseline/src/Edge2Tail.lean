import Edge2Moments

/-! A polynomial minorant proves a two-sided small-ball estimate from the
fourth moment. The non-strict form also covers zero variance. -/
namespace Edge2
open Finset
noncomputable section
variable {α : Type} [Fintype α] {n : ℕ}

theorem minorant (s z : ℝ) (hs : 0 ≤ s) :
    2*s^3*z + s^2*z^2 - (1/12)*z^4 ≤ 12*s^4*flag (0 ≤ z) := by
  by_cases hz : 0 ≤ z
  · rw [flag_yes hz]
    nlinarith only [sq_nonneg (s*z-3*s^2),sq_nonneg (z^2-8*s^2),
      show 0 ≤ s^4 by positivity]
  · rw [flag_no hz]
    have e : 0 ≤ 2*s^3+s^2*z-z^3/12 := by
      have hh := mul_nonneg (sq_nonneg (z+2*s)) (show 0 ≤ 4*s-z by linarith)
      nlinarith only [hh,show 0 ≤ s^3 by positivity]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos e (le_of_not_ge hz)]

theorem oneSide {P F : α → ℝ} (h : Dist P) (h0 : E P F = 0)
    (h4 : E P (fun x => F x ^ 4) ≤ 6 * E P (fun x => F x ^ 2) ^ 2) :
    1/24 ≤ E P (fun x => flag (0 ≤ F x)) := by
  let v := E P (fun x => F x ^ 2)
  have hv : 0 ≤ v := h.nn fun _ => sq_nonneg _
  by_cases hz : v = 0
  · have each (x : α) : P x * F x ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun y _ =>
        mul_nonneg (h.1 y) (sq_nonneg (F y)))).mp hz x (mem_univ _)
    have eq : E P (fun x => flag (0 ≤ F x)) = ∑ x, P x := by
      apply sum_congr rfl
      intro x _
      rcases mul_eq_zero.mp (each x) with e|e
      · rw [e,zero_mul]
      have hf : F x = 0 := by nlinarith
      simp [hf,flag]
    rw [eq,h.2]
    norm_num
  let s := Real.sqrt v
  have h2 : s^2 = v := Real.sq_sqrt hv
  have ss : s^4 = v^2 := by rw [← h2]; ring
  have a := h.mono (fun x => minorant s (F x) (Real.sqrt_nonneg v))
  simp only [E_sub,E_add,E_scale,h0,h2,ss] at a
  apply le_of_mul_le_mul_left _ (show 0 < v^2 by exact sq_pos_of_ne_zero hz)
  unfold v at *
  nlinarith only [a,h4]

def mean (r y : Vec n) := ∑ j, y j*r j
def pay (y : Vec n) (x : Row n) := ∑ j, y j*bit (x j)

theorem bothSides {r : Vec n} (hr : ∀ j, Regular (r j)) (y : Vec n) :
    1/24 ≤ E (bits r) (fun x => flag (mean r y ≤ pay y x)) ∧
    1/24 ≤ E (bits r) (fun x => flag (pay y x ≤ mean r y)) := by
  have d := bitsDist (fun j => (hr j).valid)
  obtain ⟨h0,h4⟩ := moments r y hr univ
  have eq (x : Row n) : Z r y univ x = pay y x - mean r y := by
    simp only [Z,zbit,mul_sub,sum_sub_distrib,pay,mean]
  constructor
  · simpa only [eq,sub_nonneg] using oneSide d h0 h4
  · have hn : E (bits r) (fun x => -Z r y univ x) = 0 := by
      simpa only [E,mul_neg,sum_neg_distrib,neg_eq_zero] using h0
    have hn4 : E (bits r) (fun x => (-Z r y univ x)^4) ≤
        6*E (bits r) (fun x => (-Z r y univ x)^2)^2 := by
      simp only [show ∀ z : ℝ, (-z)^4=z^4 by intro z;ring,neg_sq]
      exact h4
    simpa only [eq,neg_sub,sub_nonneg] using oneSide d hn hn4

#print axioms bothSides
end
end Edge2
