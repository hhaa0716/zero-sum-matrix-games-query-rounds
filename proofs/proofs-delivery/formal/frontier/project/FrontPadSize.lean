import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Scaled powers are dense enough, multiplicatively, to transfer the
polynomial query exponent from the block dimensions to all large squares. -/
namespace Paper01.FrontPadSize

/-- The interpolation constant is uniform in the lower cutoff on the base m. -/
theorem bracket (P L : ℕ) (hP : 0<P) (hL : 0<L) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ,
      M ≤ m ∧ 0 < m ∧ P*m^L ≤ n ∧
      (n:ℝ)^(1+1/(L:ℝ)) ≤ C*((m:ℝ)^L*m) := by
  let d : ℝ := (P:ℝ)*2^L
  let e : ℝ := 1+1/(L:ℝ)
  have hd : 0<d := by dsimp [d]; positivity
  have he : 0≤e := by dsimp [e]; positivity
  refine ⟨d^e, Real.rpow_pos_of_pos hd _, ?_⟩
  intro M
  refine ⟨P*(max M 1)^L, ?_⟩
  intro n hn
  let m := Nat.nthRoot L (n/P)
  have hlo : max M 1 ≤ m := (Nat.le_nthRoot_iff hL.ne').2
    ((Nat.le_div_iff_mul_le hP).2 (by simpa [Nat.mul_comm] using hn))
  have hm : 0<m := (le_max_right M 1).trans hlo
  have hp : m^L ≤ n/P := (Nat.le_nthRoot_iff hL.ne').1 (le_refl m)
  have hfit : P*m^L ≤ n := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hP).1 hp
  have hupper : n < (m+1)^L*P :=
    (Nat.div_lt_iff_lt_mul hP).1 (Nat.lt_pow_nthRoot_add_one hL.ne' (n/P))
  have htop : n ≤ (P*2^L)*m^L := by
    calc
      n ≤ (m+1)^L*P := hupper.le
      _ ≤ (2*m)^L*P := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) L)
      _ = (P*2^L)*m^L := by rw [mul_pow]; ac_rfl
  have upper : (n:ℝ) ≤ d*(m:ℝ)^L := by
    dsimp [d]
    exact_mod_cast htop
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hl' : (0:ℝ)<L := by exact_mod_cast hL
  have power : ((m:ℝ)^L)^e = (m:ℝ)^L*m := by
    rw [← Real.rpow_natCast_mul hm'.le]
    have eqn : (L:ℝ)*e = (L:ℝ)+1 := by dsimp [e]; field_simp
    rw [eqn,Real.rpow_add hm',Real.rpow_natCast,Real.rpow_one]
  refine ⟨m, (le_max_left M 1).trans hlo, hm, hfit, ?_⟩
  calc
    (n:ℝ)^e ≤ (d*(m:ℝ)^L)^e := Real.rpow_le_rpow (by positivity) upper he
    _ = d^e*((m:ℝ)^L*m) := by rw [Real.mul_rpow hd.le (by positivity),power]

#print axioms bracket
end Paper01.FrontPadSize
