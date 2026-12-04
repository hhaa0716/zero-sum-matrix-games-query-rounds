import Mathlib.Tactic

/-! The quadratic growth used in Appendix J.2. Only the first-layer head
coordinates have a quadratic penalty; other components of a head may tie. -/
namespace RankCheck.J2Strong
open scoped BigOperators

variable {Q I : Type*} [Fintype I]

def energy (x : I → ℝ) : ℝ := ∑ i, (x i)^2

noncomputable def objective (base : Q → ℝ) (slot : Q → I → ℝ) (μ : ℝ) (q : Q) : ℝ :=
  base q + μ * (Fintype.card I : ℝ) / 2 * energy (slot q)

/-- A pointwise maximum of affine payoff functions is convex.  Compact
attainment may be supplied over an arbitrary, even infinite, strategy set. -/
theorem max_affine_mix {P : Type*} (mix : ℝ → Q → Q → Q)
    (score : P → Q → ℝ) (base : Q → ℝ)
    (dominates : ∀ p q, score p q ≤ base q)
    (attains : ∀ q, ∃ p, score p q = base q)
    (affine : ∀ p x y t, 0 ≤ t → t ≤ 1 →
      score p (mix t x y) = (1-t)*score p x + t*score p y)
    (x y : Q) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    base (mix t x y) ≤ (1-t)*base x + t*base y := by
  obtain ⟨p, hp⟩ := attains (mix t x y)
  rw [← hp, affine p x y t ht ht']
  exact add_le_add (mul_le_mul_of_nonneg_left (dominates p x) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (dominates p y) ht)

private theorem energy_mix (x y : I → ℝ) (t : ℝ) :
    energy (fun i => (1-t)*x i+t*y i) =
      (1-t)*energy x + t*energy y - t*(1-t)*energy (fun i => y i-x i) := by
  unfold energy
  calc
    _ = ∑ i, ((1-t)*(x i)^2 + t*(y i)^2 - t*(1-t)*(y i-x i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem segment_endpoint {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → (1-t)*a ≤ b) : a ≤ b := by
  by_contra! hab
  have ha : 0 < a := hb.trans_lt hab
  let t := (a-b)/(2*a)
  have ht : 0 < t := div_pos (sub_pos.mpr hab) (by positivity)
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 2*a)).2 (by linarith)
  have heq : t*(2*a) = a-b := div_mul_cancel₀ _ (by positivity)
  nlinarith [h t ht ht']

/-- At any exact minimizer, the objective grows quadratically in the
first-layer l1 distance with the actual `μ/2` coefficient from the paper.
The hypotheses are convexity of the nonquadratic part and a coordinate-
preserving feasible mixture, even for an abstract ambient head type. -/
theorem minimizer_growth (mix : ℝ → Q → Q → Q) (base : Q → ℝ)
    (slot : Q → I → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hslot : ∀ x y t, 0 ≤ t → t ≤ 1 → ∀ i,
      slot (mix t x y) i = (1-t)*slot x i+t*slot y i)
    (hconv : ∀ x y t, 0 ≤ t → t ≤ 1 →
      base (mix t x y) ≤ (1-t)*base x+t*base y)
    (x : Q) (hmin : ∀ z, objective base slot μ x ≤ objective base slot μ z)
    (y : Q) :
    objective base slot μ x + μ/2*(∑ i, |slot y i-slot x i|)^2 ≤
      objective base slot μ y := by
  let G := objective base slot μ
  let c : ℝ := μ * Fintype.card I / 2
  let E := energy (fun i => slot y i-slot x i)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hx : G x ≤ G y := hmin y
  have grow : c*E ≤ G y-G x := by
    apply segment_endpoint (sub_nonneg.mpr hx)
    intro t ht ht1
    have hlin : slot (mix t x y) = fun i => (1-t)*slot x i+t*slot y i :=
      funext (hslot x y t ht.le ht1)
    have hr := congrArg (fun z : ℝ => c*z) (energy_mix (slot x) (slot y) t)
    have hq := hmin (mix t x y)
    change base x+c*energy (slot x) ≤ base (mix t x y)+c*energy (slot (mix t x y)) at hq
    rw [hlin] at hq
    apply le_of_mul_le_mul_left (a := t) _ ht
    change t*((1-t)*(c*energy (fun i => slot y i-slot x i))) ≤
      t*((base y+c*energy (slot y))-(base x+c*energy (slot x)))
    nlinarith [hconv x y t ht.le ht1]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ : Finset I)
    (fun _ => (1:ℝ)) (fun i => |slot y i-slot x i|)
  have norm_bound : (∑ i, |slot y i-slot x i|)^2 ≤ (Fintype.card I : ℝ)*E := by
    simpa [E, energy, sq_abs] using cs
  have final := mul_le_mul_of_nonneg_left norm_bound (by positivity : 0 ≤ μ/2)
  change G x + _ ≤ G y
  dsimp [c] at grow
  nlinarith

/-- Specialization to the conditional objective formed after maximizing
the other head. An affine term independent of the minimizing head may
be included in each maximizing player's score. -/
theorem maximized_head_growth {P : Type*} (mix : ℝ → Q → Q → Q)
    (score : P → Q → ℝ) (base : Q → ℝ) (slot : Q → I → ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (dominates : ∀ p q, score p q ≤ base q)
    (attains : ∀ q, ∃ p, score p q = base q)
    (affine : ∀ p x y t, 0 ≤ t → t ≤ 1 →
      score p (mix t x y) = (1-t)*score p x+t*score p y)
    (hslot : ∀ x y t, 0 ≤ t → t ≤ 1 → ∀ i,
      slot (mix t x y) i = (1-t)*slot x i+t*slot y i)
    (x : Q) (hmin : ∀ z, objective base slot μ x ≤ objective base slot μ z)
    (y : Q) :
    objective base slot μ x + μ/2*(∑ i, |slot y i-slot x i|)^2 ≤
      objective base slot μ y :=
  minimizer_growth mix base slot hμ hslot
    (max_affine_mix mix score base dominates attains affine) x hmin y

#print axioms maximized_head_growth

end RankCheck.J2Strong
