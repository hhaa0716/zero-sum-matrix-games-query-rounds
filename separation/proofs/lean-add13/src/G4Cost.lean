import G4Sign
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset Real
open scoped Classical
noncomputable section
variable {n : ℕ} {s ρ : ℝ}

theorem move_log {p : Actions n} (v : Cell n → ℝ) (hp : ∀ a, 0 < v a) :
    E (move p) (fun c => log (v c)) ≤ log (E (move p) v) := by
  let m := E (move p) v
  have u : 0 < m := by
    obtain ⟨a,ha⟩ : ∃ a, 0 < move p a := by
      by_contra! e
      have z := sum_nonpos (s:=univ) (fun a _ => e a)
      rw [(move_ok p).2] at z
      norm_num at z
    exact sum_pos' (fun c _ => mul_nonneg ((move_ok p).1 c) (hp c).le)
      ⟨a,mem_univ a,mul_pos ha (hp a)⟩
  have z (a : Cell n) : m * (log (v a) - log m) ≤ v a - m := by
    have g := Real.log_le_sub_one_of_pos (div_pos (hp a) u)
    rw [Real.log_div (hp a).ne' u.ne'] at g
    have d := mul_le_mul_of_nonneg_left g u.le
    rwa [mul_sub m (v a / m) 1,mul_div_cancel₀ _ u.ne',mul_one] at d
  have g := E_mono (move_ok p) z
  rw [E_mul,E_sub,E_const (move_ok p),E_sub,E_const (move_ok p)] at g
  change m * (_ - log m) ≤ m - m at g
  apply sub_nonpos.mp
  apply le_of_mul_le_mul_left _ u
  rw [mul_zero]
  rwa [sub_self m] at g

theorem sign_log {m x y : ℝ} (hm : -1<m ∧ m<1) (hx : 0 < x) (hy : 0 < y) :
    (log x + log y + log (1-m^2))/2 ≤ log (((1+m)/2)*x + ((1-m)/2)*y) := by
  have h1 : 0 < 1+m := by linarith [hm.1]
  have h2 : 0 < 1-m := by linarith [hm.2]
  have h0 : 0 < 1-m^2 := by nlinarith [mul_pos h1 h2]
  have am : x*y*(1-m^2) ≤ (((1+m)/2)*x + ((1-m)/2)*y)^2 := by
    linarith only [sq_nonneg ((1+m)*x - (1-m)*y)]
  have g := log_le_log (by positivity) am
  rw [log_mul (mul_pos hx hy).ne' h0.ne',log_mul hx.ne' hy.ne',log_pow] at g
  norm_num at g
  linarith

theorem alt_log (i j k : Fin n) (hs : 0<s) (hu : s<1/2) :
    -(if j=i then 3*s^2 else 0) ≤ log (1 - (alt i s j k)^2) / 2 := by
  unfold alt
  split
  · let a := 1 - (-3*s/2)^2
    have h : 7/16 ≤ a := by unfold a; nlinarith
    have u : 0 < a := by linarith
    have g := log_le_sub_one_of_pos (inv_pos.mpr u)
    rw [log_inv] at g
    have d : a⁻¹ ≤ 6*s^2+1 := by
      rw [← one_div]
      apply (div_le_iff₀ u).mpr
      have v := mul_le_mul_of_nonneg_left h (sq_nonneg s)
      unfold a at *
      linarith [sq_nonneg s]
    change -(3*s^2) ≤ log a / 2
    linarith
  · norm_num

variable [NeZero n]
theorem leaf_mass (p : Actions n) (i : Fin n) (hs : 0<s)
    (hg : gap (alt i s) p ≤ s) : 1 ≤ 3 * p.1.val i := by
  have r : E p.1.val (fun k => alt i s k i) = p.1.val i * (-3*s/2) := by
    simp [E,alt]
  have c : E p.2.val (alt i s i) = -3*s/2 := by
    rw [show alt i s i = (fun _ => -3*s/2) by funext j; simp [alt], E_const p.2.property]
  have e := le_sup' (s:=univ) (fun j => E p.1.val (fun k => alt i s k j)) (mem_univ i)
  have f := inf'_le (s:=univ) (fun j => E p.2.val (alt i s j)) (mem_univ i)
  have g := (sub_le_sub e f).trans hg
  rw [r,c] at g
  apply le_of_mul_le_mul_right _ hs
  linarith

#print axioms move_log
#print axioms sign_log
#print axioms alt_log
#print axioms leaf_mass
end
end Review.Manuscript.Observed
