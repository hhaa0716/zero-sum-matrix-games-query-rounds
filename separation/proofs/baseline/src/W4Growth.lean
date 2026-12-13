import W4Walk
import W4Base

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
noncomputable section
variable {n M J t k : ℕ} {s : ℝ} {P : Param n M s}

theorem weight_step_pair (P : Param n M s) (u : State) (hw : 1 ≤ u.w)
    {g : ℝ} (hg : |g| ≤ 1) (z : Bool) :
    (step P.p P.η P.H u g z).w ≤ u.w * exp (2*P.η) ∧
    (u.on = true → u.w ≤ (step P.p P.η P.H u g z).w * exp (2*P.η)) := by
  have e := P.he
  have j := P.eu
  have add := Real.add_one_le_exp (2*P.η)
  have hp : 0 ≤ u.w := zero_le_one.trans hw
  obtain ⟨lo,hi⟩ := abs_le.mp hg
  constructor
  · have low : 1 ≤ u.w * exp (2*P.η) :=
      hw.trans (le_mul_of_one_le_right hp (by linarith))
    simp only [step]
    split
    · exact max_le low (mul_le_mul_of_nonneg_left (by nlinarith) hp)
    exact low
  intro on
  have r : 1 ≤ (1+P.η*g)*exp (2*P.η) := by
    calc
      1 ≤ (1-P.η)*(2*P.η+1) := by nlinarith
      _ ≤ (1+P.η*g)*exp (2*P.η) :=
        mul_le_mul (by nlinarith) add (by positivity) (by nlinarith)
  simp only [step,on,if_true]
  have b := le_mul_of_one_le_right hp r
  rw [← mul_assoc] at b
  exact b.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)

variable {A : Board n} {a : Grid n J} {x y : Match P}

theorem Walk.follow [NeZero n] (path : Walk P A x k y) (r : Reach P A t x) :
    Reach P A (t+k) y := by
  induction path with
  | start => exact r
  | move _ d ih => exact ih.move d

theorem Walk.weight [NeZero n] (path : Walk P (board a) x k y) (h : 0<J)
    (r : Reach P (board a) t x) (i : Label n) :
    (y.X i).w ≤ (x.X i).w * exp (2*P.η*k) ∧
    ((x.X i).on = true → (y.X i).on = true ∧
      (x.X i).w ≤ (y.X i).w * exp (2*P.η*k)) := by
  induction path with
  | start => simp
  | @move k z path d ih =>
    obtain ⟨up,down⟩ := weight_step_pair P (z.X i)
      (w_ge ((path.follow r).valid h i)) (gain_bound_grid a h d.1 i) d.2
    have eq : exp (2*P.η*((k+1:ℕ):ℝ)) = exp (2*P.η*k) * exp (2*P.η) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [eq]
    constructor
    · rw [← mul_assoc]
      exact up.trans (mul_le_mul_of_nonneg_right ih.1 (exp_pos _).le)
    intro hy
    obtain ⟨on,b⟩ := ih.2 hy
    refine ⟨on_mono on,?_⟩
    rw [mul_comm (exp _),← mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_right (down on) (exp_pos _).le)

#print axioms weight_step_pair
#print axioms Walk.follow
#print axioms Walk.weight
end
end Thin
