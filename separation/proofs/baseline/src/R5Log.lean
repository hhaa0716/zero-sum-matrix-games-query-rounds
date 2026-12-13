import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import V2Finite

namespace RoundBudget
open Real
open scoped Classical
noncomputable section
def tower : ℕ → ℝ
  | 0 => 1
  | k+1 => exp (tower k)

theorem tower_bound (n : ℕ) : n+1 ≤ tower n := by
  induction n with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower,Nat.cast_succ]
    linarith [add_one_le_exp (tower k)]

theorem tower_mono : Monotone tower := by
  apply monotone_nat_of_le_succ
  intro i
  rw [tower]
  linarith [add_one_le_exp (tower i)]

theorem unbounded (x : ℝ) : ∃ k, x ≤ tower k := by
  obtain ⟨k,h⟩ := exists_nat_gt x
  exact ⟨k,by linarith [tower_bound k]⟩

def star (x : ℝ) := Nat.find (unbounded x)

variable {x y : ℝ} {n : ℕ}
theorem star_le : star x ≤ n ↔ x ≤ tower n := by
  constructor
  · exact fun h => (Nat.find_spec (unbounded x)).trans (tower_mono h)
  · exact Nat.find_min' (unbounded x)

theorem star_mono (h : x≤y) : star x ≤ star y :=
  star_le.mpr (h.trans (star_le.mp (le_refl _)))

theorem star_zero : star x = 0 ↔ x ≤ 1 := by
  rw [←Nat.le_zero,star_le,tower]

theorem star_exp (h : 1≤x) : star (exp x) = star x+1 := by
  apply le_antisymm
  · rw [star_le,tower,exp_le_exp]
    exact star_le.mp le_rfl
  · have nz : star (exp x) ≠ 0 := by
      rw [Ne,star_zero]
      linarith [add_one_le_exp x]
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero nz
    rw [e,Nat.succ_le_succ_iff,star_le,← exp_le_exp,←tower,←star_le]
    exact e.le

theorem star_log (h : 1<x) : star x = star (log x)+1 := by
  by_cases e : 1≤log x
  · simpa [exp_log (show 0<x by linarith)] using star_exp e
  have u : star x ≤ 1 := by
    rw [star_le]
    exact (log_le_iff_le_exp (show 0<x by linarith)).mp (le_of_not_ge e)
  have nz : star x ≠ 0 := fun eq => h.not_ge (star_zero.mp eq)
  rw [star_zero.mpr (le_of_not_ge e)]
  omega

theorem star_product (hx : 1≤x) (hy : 1≤y) : star (x*y) ≤ max (star x) (star y) + 2 := by
  let u := max x y
  have h : 1 ≤ u := le_trans hx (le_max_left ..)
  have a : star u ≤ max (star x) (star y) := by
    unfold u
    rcases max_choice x y with r|r
    · rw [r];apply le_max_left
    · rw [r];apply le_max_right
  have e := add_one_le_exp (u/2)
  have f : 2*u ≤ exp u := by
    have l := pow_le_pow_left₀ (show 0 ≤ u/2+1 by linarith) e 2
    rw [sq (exp _),←exp_add,show u/2+u/2=u by ring] at l
    nlinarith [sq_nonneg (u/2-1)]
  have k : x*y ≤ exp (exp u) := by
    refine le_trans (mul_le_mul (le_max_left x y) (le_max_right x y) (by linarith) (by linarith : 0≤u)) ?_
    have b : u ≤ exp u := by linarith
    apply le_trans (mul_self_le_mul_self (by linarith : 0≤u) b)
    rw [←exp_add,exp_le_exp]
    linarith
  have d := star_mono k
  rw [star_exp (by linarith : 1 ≤ exp u),star_exp h] at d
  omega

theorem star_sq (hx : 1≤x) : star (x^2) ≤ star x+2 := by
  simpa [sq] using star_product hx hx

theorem star_factor (hx : 1≤x) (hy : 1≤y) : star (x*y) ≤ star x + star y + 2 :=
  (star_product hx hy).trans (by omega)

def depth (n : ℕ) (q : ℝ) : ℕ := 1 + star n - star q

#print axioms star_exp
#print axioms star_log
#print axioms star_product
end
end RoundBudget

