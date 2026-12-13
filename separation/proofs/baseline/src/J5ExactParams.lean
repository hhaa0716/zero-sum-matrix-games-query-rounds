import V2Scale
import Edge2Marks

namespace Edge2.Exact
open Finset Real Filter
noncomputable section
variable {m n k : ℕ} {s p K : ℝ}

def small (n : ℕ) (s : ℝ) : Prop := s ≤ (n:ℝ)^(-(1:ℝ)/10)
open scoped Classical in
def expected (n : ℕ) (s : ℝ) := (if small n s then 1 else log n) / (65536*s^2)
def count (n : ℕ) := n / 4
def density (n : ℕ) (s : ℝ) := expected n s / (count n:ℝ)

structure Good (n : ℕ) : Prop where
  big : 100 ≤ (n:ℝ)
  hl : 1 ≤ log n
  growth : 1000000*log n ≤ (n:ℝ)^((1:ℝ)/5)

theorem eventual : ∀ᶠ n : ℕ in atTop, Good n := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (100:ℕ),h.eventually (eventually_ge_atTop 1),
    Matched.dominates (by norm_num : (0:ℝ)<1/5) (by norm_num : (0:ℝ)<1000000)]
    with n hn l g
  exact ⟨by exact_mod_cast hn,l,g⟩

namespace Good
variable (g : Good n)
include g
theorem pos : 0 < (n:ℝ) := by linarith [g.big]
theorem countBounds :
    0 < count n ∧ (count n:ℝ) ≤ n/4 ∧ (n:ℝ) ≤ 5*count n := by
  have e : 100 ≤ n := by exact_mod_cast g.big
  unfold count
  refine ⟨by omega,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    exact_mod_cast (show n/4*4 ≤ n by omega)
  · exact_mod_cast (show n ≤ 5*(n/4) by omega)

theorem lim : 1000000*log n ≤ √(n:ℝ) := by
  rw [sqrt_eq_rpow]
  exact g.growth.trans (rpow_le_rpow_of_exponent_le (by linarith [g.big]) (by norm_num))

theorem divide (hs : 0 < s) :
    (small n s → log n * s^2 ≤ 1) ∧
    (¬small n s → 48*log n*exp (log n/4) ≤ (n:ℝ)*s^2) := by
  let x := (n:ℝ)^((1:ℝ)/5)
  let y := (n:ℝ)^(-(1:ℝ)/10)
  have pn := g.pos
  have l := g.hl
  have px : 0 < x := by unfold x;positivity
  have py : 0 < y := by unfold y;positivity
  have u : x^5 = n := by
    unfold x;rw [←rpow_mul_natCast pn.le];norm_num
  have v : x*y^2 = 1 := by
    unfold x y;rw [←rpow_mul_natCast pn.le,←rpow_add pn];norm_num
  have a : 1000000*log n ≤ x := g.growth
  constructor
  · intro h
    exact (mul_le_mul (show log n ≤ x by linarith)
      (pow_le_pow_left₀ hs.le (show s ≤ y from h) 2) (sq_nonneg s) px.le).trans_eq v
  · intro h
    have b : exp (log n/4) ≤ x^2 := by
      unfold x
      rw [←rpow_mul_natCast pn.le,Real.rpow_def_of_pos pn]
      apply exp_le_exp.mpr;push_cast;linarith
    have c : 1 ≤ x := by linarith
    have d : x^4 ≤ (n:ℝ)*s^2 := by
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ py.le
        (show y ≤ s from le_of_not_ge h) 2) pn.le
      rw [←u] at z ⊢
      linarith only [z,congrArg (fun r : ℝ => x^4*r) v]
    calc
      _ ≤ x*x^2 := mul_le_mul (by linarith) b (exp_pos _).le px.le
      _ = x^3 := by ring
      _ ≤ x^4 := pow_le_pow_right₀ c (by decide)
      _ ≤ _ := d

theorem parameters (hs : 0 < s) (hu : s≤1/200) (t : 1 ≤ (n:ℝ)*s^2) :
    0 < expected n s ∧ log n ≤ 65536 * expected n s ∧
      0 < density n s ∧ density n s < 1/2 ∧ count n * density n s = expected n s := by
  have p := g.pos
  have l := g.hl
  have cm := g.countBounds
  have m : 0 < (count n:ℝ) := by exact_mod_cast cm.1
  have k : log n ≤ 65536 * expected n s ∧ 2*expected n s < count n := by
    unfold expected
    split
    next h =>
      constructor
      · field_simp;linarith [(g.divide hs).1 h]
      · field_simp
        linarith only [t,mul_le_mul_of_nonneg_right cm.2.2 (sq_nonneg s),sq_nonneg s]
    next h =>
      have e := (g.divide hs).2 h
      have u := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (show 0 ≤ log n/4 by linarith))
        (by linarith : 0 ≤ log n)
      constructor
      · field_simp
        nlinarith [mul_le_of_le_one_right (show 0 ≤ log n by linarith)
          (show s^2 ≤ 1 by nlinarith)]
      · field_simp
        linarith only [e,u,mul_le_mul_of_nonneg_right cm.2.2 (sq_nonneg s),l]
  have pk : 0 < expected n s := by linarith [k.1]
  unfold density
  exact ⟨pk,k.1,by positivity,(div_lt_iff₀ m).mpr (by linarith [k.2]),
    mul_div_cancel₀ _ m.ne'⟩

#print axioms parameters
end Good
end
end Edge2.Exact