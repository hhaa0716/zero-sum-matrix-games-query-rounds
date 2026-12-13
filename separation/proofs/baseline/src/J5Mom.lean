import J5Slice

namespace J5Hull
open Finset Matched
open scoped Classical
noncomputable section
variable {m t M : ℕ}

variable [Nonempty (Slice m t)] {w : Vec m}
local notation "P" => rand (Slice m t)

theorem inv (i j : Fin m) (f : Slice m t → ℝ) : (P).E (fun A => f (sw i j A)) = (P).E f :=
  Equiv.sum_comp (twice i j).toPerm (fun A => (P).wt A * f A)

theorem sumLaw {ι : Type} [Fintype ι] (f : Slice m t → ι → ℝ) :
    (P).E (fun A => ∑ i, f A i) = ∑ i, (P).E (fun A => f A i) := by
  simp only [Law.E,mul_sum]
  rw [sum_comm]

theorem avg (h : Unit w) (f : ℝ → ℝ) :
    (P).E (fun A => ∑ i, ∑ j, delta w A i j * (f (X w A) - f (X w (sw i j A)))) =
      (4*(m:ℝ)) * (P).E (fun A => X w A * f (X w A)) := by
  have avg1 : (P).E (fun A => ∑ i, ∑ j, delta w A i j * f (X w A)) =
      (2*(m:ℝ)) * (P).E (fun A => X w A * f (X w A)) := by
    simp only [← sum_mul,h.first,mul_assoc]
    simpa only [mul_assoc] using Law.smul (P) (2*m) (fun A => X w A * f (X w A))
  have flip (i j : Fin m) :
      (P).E (fun A => delta w A i j * f (X w (sw i j A))) =
      (-1) * (P).E (fun A => delta w A i j * f (X w A)) := by
    rw [← inv i j (fun A => delta w A i j * f (X w (sw i j A))),← Law.smul]
    congr 1
    funext A
    unfold delta;rw [twice i j];ring
  have avg2 : (P).E (fun A => ∑ i, ∑ j, delta w A i j * f (X w (sw i j A))) =
      (-1) * (P).E (fun A => ∑ i, ∑ j, delta w A i j * f (X w A)) := by
    simp only [sumLaw,flip,← mul_sum]
  simp only [mul_sub,sum_sub_distrib,← Law.sub,avg2,avg1];ring

theorem mean0 (hm : 0 < m) (h : Unit w) : (P).E (X w) = 0 := by
  have a := avg (t:=t) h (fun _ => 1)
  simp only [sub_self,mul_zero,sum_const_zero,Law.const,mul_one] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (by positivity)

theorem var (hm : 0 < m) (lo : m ≤ 3*t) (hi : 3*t ≤ 2*m) (h : Unit w) :
    1/6 ≤ (P).E (fun A => X w A^2) := by
  have a := avg (t:=t) h (fun x => x)
  have b := (P).mono (h.lower lo hi)
  rw [Law.const] at b
  simp only [← show ∀ (A : Slice m t) i j, delta w A i j =
      X w A-X w (sw i j A) from fun _ _ _ => rfl, ← sq] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  linarith

theorem fourth (hm : 0 < m) (h : Unit w) :
    (P).E (fun A => X w A^4) ≤ 2*(P).E (fun A => X w A^2) := by
  have e (x y : ℝ) :
      (x-y)*(x^3-y^3) ≤ 2*((x-y)^2*x^2+(x-y)^2*y^2) := by
    nlinarith only [sq_nonneg ((x-y)*x),sq_nonneg ((x-y)*y),sq_nonneg ((x-y)^2)]
  have point (A : Slice m t) :
      (∑ i, ∑ j, delta w A i j * (X w A ^ 3-X w (sw i j A) ^ 3)) ≤
       ∑ i, ∑ j, 2*(delta w A i j ^ 2 * X w A^2 +
                      delta w A i j ^ 2 * X w (sw i j A)^2) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => e (X w A) (X w (sw i j A))))
  have flip (i j : Fin m) :
      (P).E (fun A => delta w A i j ^ 2 * X w (sw i j A)^2) =
      (P).E (fun A => delta w A i j ^ 2 * X w A^2) := by
    rw [← inv i j (fun A => delta w A i j ^ 2 * X w (sw i j A)^2)]
    congr 1
    funext A
    unfold delta;rw [twice i j];ring
  have a := (P).mono point
  rw [avg h (fun x => x^3)] at a
  have eq :
      (P).E (fun A => ∑ i, ∑ j, 2*(delta w A i j ^ 2 * X w A^2 +
                      delta w A i j ^ 2 * X w (sw i j A)^2)) =
      4 * (P).E (fun A => ∑ i, ∑ j, delta w A i j ^ 2 * X w A^2) := by
    simp only [sumLaw,Law.smul,Law.add,flip,←mul_sum,sum_add_distrib]
    ring
  rw [eq] at a
  have c := (P).mono (fun A => mul_le_mul_of_nonneg_right (h.upper A) (sq_nonneg (X w A)))
  rw [Law.smul _ (2*(m:ℝ))] at c
  simp only [←sum_mul,show ∀ x : ℝ, x*x^3=x^4 by intro x;ring] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  linarith

theorem positive (hm : 0 < m) (lo : m ≤ 3*t) (hi : 3*t ≤ 2*m) (h : Unit w) :
    1/48 ≤ (P).E (fun A => max (X w A) 0) := by
  have e (x : ℝ) : x^2 ≤ 4*max x 0 - 2*x + (1/4)*x^4 := by
    have a : x^2 ≤ 2*|x| + (1/4)*x^4 := by
      rcases le_total |x| 2 with hx|hx
      · nlinarith [sq_abs x,abs_nonneg x,sq_nonneg (x^2)]
      · nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ x^2 by nlinarith [sq_abs x]) (sq_nonneg x),abs_nonneg x]
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx];rw [abs_of_nonneg hx] at a;linarith
    · rw [max_eq_right hx];rw [abs_of_nonpos hx] at a;linarith
  have h1 := (P).mono (fun A => e (X w A))
  simp only [Law.add,← Law.sub,Law.smul,mean0 hm h] at h1
  linarith [fourth (t:=t) hm h,var hm lo hi h]

#print axioms positive
end
end J5Hull