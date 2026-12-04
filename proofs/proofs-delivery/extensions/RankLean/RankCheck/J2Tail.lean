import Mathlib.Tactic
import RankCheck.J2Strong

/-! The conditional minimization in Appendix J.2 after maximizing the row
head. The tilt is the gain of one fixed alternative tail. The bound is one
sided; applying the same result to the sign-reversed game treats the column.
-/
namespace RankCheck.J2Tail

noncomputable section
open scoped BigOperators

def tiltedValue {Q : Type*} (F gain : Q → ℝ) (θ : ℝ) : ℝ :=
  ⨅ q, F q + θ * gain q

/-- Completing the square gives a common lower bound for *all* heads in the
tilted minimization, including when ties destroy uniqueness of the full head. -/
theorem lower_tilted_value {Q : Type*} (F gain radius : Q → ℝ) (q₀ : Q)
    {μ L θ : ℝ} (hμ : 0 < μ) (hθ : 0 ≤ θ)
    (growth : ∀ q, F q₀ + μ / 2 * (radius q)^2 ≤ F q)
    (slope : ∀ q, gain q₀ - gain q ≤ L * radius q) :
    F q₀ + θ * gain q₀ - (L^2 / (2*μ)) * θ^2 ≤ tiltedValue F gain θ := by
  let : Nonempty Q := ⟨q₀⟩
  apply le_ciInf
  intro q
  have complete : θ*L*radius q - μ/2*(radius q)^2 ≤ (L^2/(2*μ))*θ^2 := by
    rw [show L^2/(2*μ)*θ^2 = (L^2*θ^2)/(2*μ) by ring,
      le_div_iff₀ (by positivity : 0 < 2*μ)]
    nlinarith [sq_nonneg (μ*radius q - θ*L)]
  nlinarith [growth q, mul_le_mul_of_nonneg_left (slope q) hθ]

/-- Optimizing the tilt by the size of the gain avoids dividing by
the outer error. This includes zero error and zero tail mass. -/
private theorem optimize {g d k : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hg : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → θ*g ≤ d+k*θ^2) :
    g ≤ max (2*d) (2*Real.sqrt (d*k)) := by
  by_cases g0 : g ≤ 0
  · exact g0.trans ((by positivity : 0 ≤ 2*d).trans (le_max_left _ _))
  by_cases big : 2*k < g
  · have h1 := hg 1 (by norm_num) le_rfl
    exact (by nlinarith : g ≤ 2*d).trans (le_max_left _ _)
  have kp : 0 < k := by linarith
  have bound := hg (g/(2*k)) (div_pos (lt_of_not_ge g0) (by positivity))
    ((div_le_one (by positivity : 0 < 2*k)).2 (le_of_not_gt big))
  field_simp at bound
  have gs : g^2 ≤ 4*(d*k) := by
    by_contra! no
    nlinarith [mul_pos kp (sub_pos.mpr no)]
  have hr := Real.sq_sqrt (mul_nonneg hd hk)
  have hpos := Real.sqrt_nonneg (d*k)
  exact (by nlinarith : g ≤ 2*Real.sqrt (d*k)).trans (le_max_right _ _)

/-- If no mixed-in alternative tail improves the conditional value by more
than d, its gain at the conditional optimizer is quantitatively small. -/
theorem gain_at_optimizer {Q : Type*} (F gain radius : Q → ℝ) (q₀ : Q)
    {μ L d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d)
    (growth : ∀ q, F q₀ + μ / 2 * (radius q)^2 ≤ F q)
    (slope : ∀ q, gain q₀ - gain q ≤ L * radius q)
    (outer : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → tiltedValue F gain θ ≤ F q₀+d) :
    gain q₀ ≤ max (2*d) (2*Real.sqrt (d*(L^2/(2*μ)))) := by
  apply optimize hd (by positivity)
  intro θ hθ hθ1
  linarith [lower_tilted_value F gain radius q₀ hμ hθ.le growth slope,
    outer θ hθ hθ1]

variable {I J : Type*} [Fintype I]

/-- For a genuine payoff block in [0,1], the two tail expectations at
each fixed head coordinate differ by at most one. -/
theorem tail_coefficient (V : I → J → ℝ) (hV : ∀ i j, V i j ∈ Set.Icc 0 1)
    (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (sumU : ∑ i, u i = 1) (sumV : ∑ i, v i = 1) (j : J) :
    |(∑ i, u i * V i j) - ∑ i, v i * V i j| ≤ 1 := by
  have aux (w : I → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
      (∑ i, w i * V i j) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (hV i j).1
    · rw [← hs]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hn i) (hV i j).2
  have h₁ := aux u hu sumU
  have h₂ := aux v hv sumV
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩

variable [Fintype J]

def tailGain (V : I → J → ℝ) (u v : I → ℝ) (β : ℝ) (q : J → ℝ) : ℝ :=
  ∑ j, (β*((∑ i, u i*V i j) - ∑ i, v i*V i j)) * q j

theorem tail_slope (V : I → J → ℝ) (hV : ∀ i j, V i j ∈ Set.Icc 0 1)
    (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (sumU : ∑ i, u i = 1) (sumV : ∑ i, v i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (q₀ q : J → ℝ) :
    tailGain V u v β q₀ - tailGain V u v β q ≤ β * ∑ j, |q₀ j-q j| := by
  unfold tailGain
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hβ]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact mul_le_of_le_one_right hβ <| tail_coefficient V hV u v hu hv sumU sumV j

/-- J.2 recovery for the actual capped-head payoff structure. A maximizing row
head contributes an affine function of the column head before the column's
quadratic penalty; the head domain is closed under the displayed mixtures.
The hypothesis on tilted values is the one-sided outer gap for this specific
tail deviation. Both the strong-growth and slope estimates are derived here. -/
theorem recover_tail_gain {P Q : Type*} (mix : ℝ → Q → Q → Q)
    (base : Q → ℝ) (score : P → Q → ℝ) (slot : Q → J → ℝ)
    (V : I → J → ℝ) (u v : I → ℝ) (q₀ : Q) {μ β d : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (hV : ∀ i j, V i j ∈ Set.Icc 0 1) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (sumU : ∑ i, u i = 1) (sumV : ∑ i, v i = 1)
    (hslot : ∀ x y t, 0 ≤ t → t ≤ 1 → ∀ j,
      slot (mix t x y) j = (1-t)*slot x j+t*slot y j)
    (dominates : ∀ p q, score p q ≤ base q) (attains : ∀ q, ∃ p, score p q = base q)
    (affine : ∀ p x y t, 0 ≤ t → t ≤ 1 →
      score p (mix t x y) = (1-t)*score p x+t*score p y)
    (minimizes : ∀ q, J2Strong.objective base slot μ q₀ ≤ J2Strong.objective base slot μ q)
    (outer : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      tiltedValue (J2Strong.objective base slot μ) (fun q => tailGain V u v β (slot q)) θ ≤
        J2Strong.objective base slot μ q₀+d) :
    tailGain V u v β (slot q₀) ≤ max (2*d) (2*Real.sqrt (d*(β^2/(2*μ)))) := by
  apply gain_at_optimizer (J2Strong.objective base slot μ) (fun q => tailGain V u v β (slot q))
      (fun q => ∑ j, |slot q j-slot q₀ j|) q₀ hμ hd
  · apply J2Strong.minimizer_growth mix base slot hμ.le hslot _ q₀ minimizes
    exact J2Strong.max_affine_mix mix score base dominates attains affine
  · intro q
    simpa only [abs_sub_comm (slot q₀ _) (slot q _)] using
      tail_slope V hV u v hu hv sumU sumV hβ (slot q₀) (slot q)
  · exact outer

#print axioms recover_tail_gain

end
end RankCheck.J2Tail
