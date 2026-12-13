import PaperExpected

/-! The varying-accuracy lower bound through the same nested-column
simulation as Appendix F, with the depth chosen in the manuscript. -/
namespace Paper01.PaperSix
open BinaryReduction.WholeWindow Real Filter
noncomputable section

variable {n R : ℕ} [NeZero n] {D : InputClass} {t : Task} {s q : ℝ}

private theorem double_pow (k : ℕ) : 2*k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    by_cases hk : k = 0
    · subst k
      decide
    · omega

/-- The slack can vary with n. Neither the round cap nor the input
class is fixed while n, s and q vary. Here q is the budget per dimension. -/
theorem diagonal_finite {d : ℝ} (hn : 1 < (n:ℝ)) (hs : 0 < s) (hq : 1 ≤ q)
    (hl : max s (log q/log n) ≤ 1/4) (hd : 0 < d) (hd' : d ≤ 1/4)
    (hbudget : 1 ≤ d*q) (hlog : log 2305 ≤ d*log q)
    (alg : Review.Manuscript.capped n D t s (n*q) R) :
    let l := max s (log q/log n)
    let r := ⌊(1-d)/l⌋₊
    2*r ≤ R ∧ 2-2*d-2*l < R*l := by
  intro l r
  have np : 0 < (n:ℝ) := by linarith
  have qp : 0 < q := by linarith
  have sl : s ≤ l := le_max_left ..
  have lp : 0 < l := hs.trans_le sl
  have low : 1 ≤ (1-d)/l := (le_div_iff₀ lp).mpr (by change l ≤ 1/4 at hl; linarith)
  have rp : 0 < r := Nat.floor_pos.mpr low
  have rp' : 0 < (r:ℝ) := by exact_mod_cast rp
  have rl : (r:ℝ)*l ≤ 1-d := (le_div_iff₀ lp).mp (Nat.floor_le (by linarith))
  have rl' : 1-d < ((r:ℝ)+1)*l := (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one _)
  have rs := (mul_le_mul_of_nonneg_left sl rp'.le).trans rl
  let z := (n:ℝ)^(1/(r:ℝ))
  have zp : 0 < z := Real.rpow_pos_of_pos np _
  have rise : 2305*q ≤ z := by
    have qN : log q ≤ l*log n :=
      (div_le_iff₀ (log_pos hn)).mp (le_max_right _ _)
    rw [← log_le_log_iff (by positivity) zp, log_mul (by norm_num) qp.ne']
    unfold z
    rw [log_rpow np, one_div, inv_mul_eq_div]
    apply (le_div_iff₀ rp').mpr
    have v : log 2305 + log q ≤ (1+d)*(l*log n) := by
      linarith only [hlog, mul_le_mul_of_nonneg_left qN (by positivity : 0 ≤ 1+d)]
    have w := mul_le_mul_of_nonneg_right rl (show 0 ≤ (1+d)*log n from
      mul_nonneg (by positivity) (log_pos hn).le)
    linarith only [mul_le_mul_of_nonneg_right v rp'.le, w,
      mul_nonneg (sq_nonneg d) (log_pos hn).le]
  have hz : 2 ≤ z := by linarith
  have power : z^r = (n:ℝ) := by
    unfold z
    rw [one_div, rpow_inv_natCast_pow np.le rp.ne']
  have big : 96 ≤ n := by
    have high : z ≤ (n:ℝ) := (le_self_pow₀ (by linarith : 1 ≤ z) rp.ne').trans_eq power
    exact_mod_cast (by linarith : (96:ℝ) ≤ n)
  have fit : 2*r ≤ n := by
    have span : (2:ℝ)^r ≤ n := (pow_le_pow_left₀ (by norm_num) hz r).trans_eq power
    exact (double_pow r).trans (by exact_mod_cast span)
  have tail : 2 ≤ (1-r*s)*z := by
    linarith only [hbudget, mul_le_mul_of_nonneg_left rise hd.le,
      mul_le_mul_of_nonneg_right rs zp.le]
  have enough : 2*r ≤ R := by
    by_contra! bad
    have floor := sharp_depth rp fit big (by omega) (by linarith only [rs,hd]) hz
      (fun _ => tail) alg
    rw [rpow_add np,rpow_one] at floor
    change n*z/2304 ≤ (n:ℝ)*q at floor
    linarith only [floor,mul_le_mul_of_nonneg_left rise np.le,mul_pos np qp]
  refine ⟨enough,?_⟩
  have e : 2*(r:ℝ) ≤ R := by exact_mod_cast enough
  linarith only [rl', mul_le_mul_of_nonneg_right e lp.le]

/-- Exact choice d = 1 / sqrt(log q) used in the diagonal argument. -/
theorem diagonal_sqrt (hn : 1 < (n:ℝ)) (hs : 0 < s) (hq : 1 ≤ q)
    (hl : max s (log q/log n) ≤ 1/4) (hlarge : max 4 (log 2305) ≤ √(log q))
    (alg : Review.Manuscript.capped n D t s (n*q) R) :
    let l := max s (log q/log n)
    let d := 1 / √(log q)
    let r := ⌊(1-d)/l⌋₊
    2*r ≤ R ∧ 2-2*d-2*l < R*l := by
  obtain ⟨h4,h5⟩ := max_le_iff.mp hlarge
  have pos : 0 < √(log q) := by linarith
  have eq : (1 / √(log q)) * log q = √(log q) := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_eq_iff pos.ne').mpr (by rw [←sq,sq_sqrt (log_nonneg hq)])
  have budget : 1 ≤ (1 / √(log q))*q := by
    have h := mul_le_mul_of_nonneg_left (log_le_self (by linarith : 0 ≤ q))
      (show 0 ≤ 1 / √(log q) by positivity)
    linarith
  exact diagonal_finite (d := 1 / √(log q)) hn hs hq hl (by positivity)
    (one_div_le_one_div_of_le (by norm_num) h4) budget (by rw [eq]; exact h5) alg

open scoped Topology
omit [NeZero n] in
/-- For any two sequences as in the paper, the same dimension threshold
works for all three tasks and both input classes, for every round cap. -/
theorem diagonal_limit (s q : ℕ → ℝ) (sp : ∀ᶠ k in atTop, 0 < s k)
    (hs : Tendsto s atTop (𝓝 0)) (hq : Tendsto q atTop atTop)
    (ha : Tendsto (fun k => log (q k) / log (k:ℝ)) atTop (𝓝 0))
    (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k] (D : InputClass) (t : Task) (R : ℕ),
      Review.Manuscript.capped k D t (s k) (k*q k) R →
      2-ε ≤ R*max (s k) (log (q k)/log (k:ℝ)) := by
  have hl : Tendsto (fun k => max (s k) (log (q k)/log (k:ℝ))) atTop (𝓝 0) := by
    simpa only [max_self] using hs.max ha
  have hy : Tendsto (fun k => √(log (q k))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp hq)
  have hd : Tendsto (fun k => 1 / √(log (q k))) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hy
  have e : 0 < ε/4 := by positivity
  filter_upwards [eventually_ge_atTop (2:ℕ), sp, hq.eventually_ge_atTop 1,
    hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hy.eventually_ge_atTop (max 4 (log 2305)),
    hl.eventually (gt_mem_nhds e), hd.eventually (gt_mem_nhds e)]
    with k h2 pos h1 small big low tiny
  intro _ D t R alg
  have hk : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have bound := (diagonal_sqrt hk pos h1 small.le big alg).2
  linarith only [bound, low, tiny]

#print axioms diagonal_limit
#print axioms diagonal_finite
#print axioms diagonal_sqrt
end
end Paper01.PaperSix
