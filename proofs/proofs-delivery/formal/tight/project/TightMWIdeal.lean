import TightMWPotential
import TightMWReadout
import TightMWMarkov

namespace Paper01.TightMWIdeal
noncomputable section
open TightMW TightMWReadout
open Paper01.Upper.IntervalSolver
variable {n : ℕ} [NeZero n]

def report (A : Board n) (h : Hist n) : ℝ :=
  midpoint h.length (rowMax A h) (colMax A h)

def Good (A : Board n) (s : ℝ) (h : Hist n) : Prop :=
  |report A h - gameValue (board A)| ≤ s/2

noncomputable instance (A : Board n) (s : ℝ) : DecidablePred (Good A s) := fun _ => Classical.propDecidable _

theorem success (A : Board n) {s η : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hη : η = s/8) (T : ℕ) (hT : 0<T)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ (T:ℝ)) :
    11/12 ≤ ev A η T [] (fun h => if Good A s h then 1 else 0) := by
  classical
  have he : 0 ≤ η := by rw [hη]; positivity
  have term (h : Hist n) (hlen : h.length = T) (bad : ¬ Good A s h) :
      (1+η)^((1+s)*(T:ℝ)) ≤ phi A η h := by
    have large : (1+s)*(T:ℝ) < (rowMax A h:ℝ) + (colMax A h:ℝ) := by
      by_contra! lo
      apply bad
      apply value_correct A h (hlen.symm ▸ hT) s
      simpa only [hlen] using lo
    have expo := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+η by linarith)
      (show (1+s)*(T:ℝ) ≤ ((rowMax A h+colMax A h:ℕ):ℝ) by exact_mod_cast large.le)
    rw [Real.rpow_natCast] at expo
    exact expo.trans (potential_lower A h η he)
  have mean := ev_phi_le A he T []
  rw [phi_empty, mul_comm] at mean
  have prob := TightMWMarkov.bad_mass A hs hs1 hη T ht (fun h => ¬ Good A s h) term mean
  have total := TightMWMarkov.ev_add_eq_one_of_length A he
    (fun h => if Good A s h then (1:ℝ) else 0)
    (fun h => if ¬Good A s h then (1:ℝ) else 0) T [] (by
      intro z _
      by_cases b : Good A s z <;> simp [b])
  linarith

#print axioms success
end
end Paper01.TightMWIdeal
