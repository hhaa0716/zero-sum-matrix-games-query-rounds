import M5Table
import RatioTheorem8

/-! Maximum strategy/value and joint/value separations.
    Lower witness at n^(-1/4), and one uniform comparison valid up to s = 1
    (exclusive). This file isolates the exact dependence on Theorem 20. -/
namespace Review.Manuscript.Ratio
open Real Filter BinaryReduction.WholeWindow Complexity
noncomputable section

def ValueBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D s, 0<s → s<1 →
    c*(min ((n:ℝ)^2) (n/s^2)*(log (2+n*s^2)/log n)) ≤ optimum P n D .value s

theorem compare (n : ℕ) {s : ℝ} (hs : 0 < s) :
    n * Dcost n s ≤
    2 * min ((n:ℝ)^2) (n/s^2) * log (2+n*s^2) := by
  have h : 0 < 1 + n*s^2 := by positivity
  have h2 : 1/2 ≤ log (2+n*s^2) := by
    have := oneHalf (show (1:ℝ) ≤ 1 + n*s^2 by linarith [show 0 ≤ (n:ℝ)*s^2 by positivity])
    rw [show 1 + (1 + (n:ℝ)*s^2) = 2 + n*s^2 by ring] at this
    exact this
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    min_mul_of_nonneg _ _ (by linarith : (0:ℝ) ≤ log (2+n*s^2))]
  apply le_min
  · have l : log (1+n*s^2) ≤ n*s^2 := by linarith [Real.log_le_sub_one_of_pos h]
    calc
      n * Dcost n s ≤ n * ((n*s^2)/s^2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l (sq_nonneg s)) (Nat.cast_nonneg n)
      _ = 2 * (n:ℝ)^2 * (1/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · have l : log (1+n*s^2) ≤ log (2+n*s^2) := Real.log_le_log h (by linarith)
    calc
      n * Dcost n s = n/s^2 * log (1+n*s^2) := by unfold Dcost; ring
      _ ≤ n/s^2 * (2 * log (2+n*s^2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

theorem ratio_upper (hb : ValueBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D t, (t = .gap ∨ t = .both) →
      ∀ s : ℝ, 0 < s → s < 1 → Q n D t s / Q n D .value s ≤ C * log n := by
  obtain ⟨c,hc,v⟩ := hb
  refine ⟨2 * 200000000004 / c,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop (2:ℕ)] with n hn hn2
  intro nz D t ht s hs hu
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show (1:ℕ) < n by omega)
  have lp := Real.log_pos hn1
  have pos : 0 < Q n D .value s :=
    lt_of_lt_of_le (by positivity : (0:ℝ) < n/3) (estimate sandwich hs hu D n).1
  have low : c * (min ((n:ℝ)^2) (n/s^2) * (log (2+n*s^2)/log n)) ≤ Q n D .value s :=
    hn terminates sandwich D s hs hu
  obtain ⟨R,_,a⟩ := Direct.theorem8 n D hs hu
  apply (div_le_iff₀ pos).mpr
  calc
    Q n D t s ≤ 200000000004 * n * Dcost n s :=
      opt_upper sandwich ⟨0,fun _ => positiveBudget⟩ (a.forget ht)
    _ ≤ 200000000004 * (2 * min ((n:ℝ)^2) (n/s^2) * log (2+n*s^2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (compare n hs) (by norm_num)
    _ = 2 * 200000000004 / c * log n *
        (c * (min ((n:ℝ)^2) (n/s^2) * (log (2+n*s^2)/log n))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)


/-- The active branch at n^(-1/4) is n*s². -/
theorem witness (n : ℕ) [NeZero n] (hn : 12 ≤ log n) :
    let s := (n:ℝ)^(-(1/4:ℝ))
    0 < s ∧ s ≤ 1/4 ∧ (n/s^2)*(log n/2) ≤ n * Thin.paperF n s := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [Real.rpow_def_of_pos hp, mul_neg, ← div_eq_mul_one_div]
  let s := exp (-(log n/4))
  have hs : 0 < s := exp_pos _
  have hu : s ≤ 1/4 := by
    unfold s
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (log n/4)])
  have he : n*s^2 = exp (log n/2) := by
    unfold s
    rw [sq, ← exp_add, ← exp_log hp, log_exp, ←exp_add]
    congr 1
    ring
  have he' : (n:ℝ)*s^2 ≤ log n/s^2 := by
    apply (le_div_iff₀ (by positivity : 0 < s^2)).mpr
    rw [he]
    unfold s
    rw [sq, ←exp_add, ←exp_add, show log n/2 + (-(log n/4) + -(log n/4)) = 0 by ring, exp_zero]
    linarith
  have l : log n/2 ≤ log (1+min (n*s^2) (log n/s^2)) := by
    rw [min_eq_left he', he]
    have hx := exp_pos (log n/2)
    exact (Real.log_exp _).symm.le.trans (Real.log_le_log hx (by linarith))
  refine ⟨hs,hu,?_⟩
  calc
    (n/s^2) * (log n/2) ≤ (n/s^2) * log (1+min (n*s^2) (log n/s^2)) :=
      mul_le_mul_of_nonneg_left l (by positivity)
    _ = n * Thin.paperF n s := by unfold Thin.paperF; ring

theorem ratio_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      let s := (n:ℝ)^(-(1/4:ℝ))
      0 < s ∧ s < 1 ∧ ∀ D t, (t = .gap ∨ t = .both) →
      c * log n ≤ Q n D t s / Q n D .value s := by
  obtain ⟨c,hc,a⟩ := RangeProof.strategy_lower.{0} (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c/(2*3000003),by positivity,?_⟩
  filter_upwards [a,logs.eventually (eventually_ge_atTop 12)] with n ha hn
  intro nz
  let s := (n:ℝ)^(-(1/4:ℝ))
  obtain ⟨hs,hu,lb⟩ := witness n hn
  have hu' : s < 1 := lt_of_le_of_lt hu (by norm_num)
  have lp : 0 < log n := by linarith
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨hs,hu',?_⟩
  intro D t ht
  obtain ⟨low,high⟩ := estimate sandwich hs hu' D n
  have pos : 0 < Q n D .value s :=
    lt_of_lt_of_le (by positivity : (0:ℝ) < n/3) low
  apply (le_div_iff₀ pos).mpr
  calc
    c/(2*3000003) * log n * Q n D .value s ≤ c/(2*3000003) * log n * (3000003*(n/s^2)) :=
      mul_le_mul_of_nonneg_left (high.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) (by positivity)
    _ = c * ((n/s^2) * (log n/2)) := by ring
    _ ≤ c * (n * Thin.paperF n s) := mul_le_mul_of_nonneg_left lb hc.le
    _ ≤ Q n D t s := by
      rw [← Thin.notation_eq]
      apply opt_lower sandwich hs
      intro q alg
      obtain ⟨Ω,m,μ,hμ,prog⟩ := toColumn alg ht
      let := m
      let := hμ
      exact ha s hs hu μ prog

#print axioms ratio_lower
#print axioms ratio_upper

end
end Review.Manuscript.Ratio