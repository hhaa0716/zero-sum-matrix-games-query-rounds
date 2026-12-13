import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RangeProof
open Real Filter
noncomputable section

/-- Work in the variable t = n s² and write y⁴ for the smaller of t
and log n / s². The fourth root leaves slack in both entropy estimates. -/
def D (n : ℕ) (s : ℝ) := min (n*s^2) (log n / s^2)
def F (n : ℕ) (s : ℝ) := (n:ℝ)/s^2 * log (1+D n s)
def fourth (x : ℝ) := exp (log x / 4)

theorem power4 {x : ℝ} (hx : 0 < x) : (fourth x)^4 = x := by
  rw [fourth,← exp_nat_mul,show (↑(4:ℕ):ℝ)*(log x/4) = log x by push_cast;ring,exp_log hx]

theorem entropy :
    ∀ᶠ t : ℝ in atTop, 1000000000 * log (3*(t+1)) ≤ Real.sqrt t := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (show (0:ℝ)<1/2000000000 by norm_num)
  filter_upwards [h,eventually_ge_atTop (6:ℝ)] with t ht ht6
  have ht0 : 0 < t := by linarith
  have a : log (3*(t+1)) ≤ 2*log t := by
    have hi := log_le_log (by positivity : 0 < 3*(t+1)) (show 3*(t+1) ≤ t^2 by nlinarith)
    simpa only [log_pow,Nat.cast_ofNat] using hi
  simp only [Real.norm_eq_abs,← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  linarith [le_abs_self (log t)]

theorem large_cutoff :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
        1000000000 * log (3*(t+1)) ≤ Real.sqrt t ∧
        1000000 ≤ fourth t ∧ 576 ≤ log (fourth t) := by
  have lim : Tendsto (fun t : ℝ => log t / 4) atTop atTop :=
    tendsto_log_atTop.atTop_div_const (by norm_num)
  have f : Tendsto fourth atTop atTop := tendsto_exp_atTop.comp lim
  obtain ⟨a,ha⟩ := eventually_atTop.1 entropy
  obtain ⟨b,hb⟩ := eventually_atTop.1 (f.eventually (eventually_ge_atTop 1000000))
  obtain ⟨c,hc⟩ := eventually_atTop.1 (lim.eventually (eventually_ge_atTop 576))
  refine ⟨max 1 (max a (max b c)),le_max_left ..,?_⟩
  intro t ht
  simp only [max_le_iff] at ht
  exact ⟨ha t ht.2.1,hb t ht.2.2.1,by rw [fourth,log_exp];exact hc t ht.2.2.2⟩

theorem expSmall {a : ℝ} (h : a ≤ -5) : exp a ≤ 1/20 := by
  have hn : 20 ≤ exp 5 := by
    have b : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) b 5
    rw [← exp_nat_mul] at h5
    norm_num at h5
    linarith
  apply (exp_le_exp.mpr h).trans
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hn

theorem floor_depth {y s : ℝ} (hy0 : 0 < y) (hy : 576 ≤ log y) (hs : 0 < s) (hs1 : s ≤ 1)
    (d : ℕ) (hd : d = ⌊log y/(576*s^2)⌋₊) :
    0 < d ∧ (1+576*s^2)^d ≤ y ∧ log y ≤ 1152*s^2*d := by
  have big : 1 ≤ log y/(576*s^2) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have dl : 1 ≤ d := by rw [hd];exact Nat.le_floor (by simpa)
  have dl' : 1 ≤ (d:ℝ) := by exact_mod_cast dl
  have dlo : (d:ℝ) ≤ log y/(576*s^2) := by rw [hd]; exact Nat.floor_le (by linarith)
  have dhi : log y/(576*s^2) < (d:ℝ)+1 := by rw [hd]; exact Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at dlo
  rw [div_lt_iff₀ (by positivity)] at dhi
  refine ⟨dl,?_,by nlinarith [mul_le_mul_of_nonneg_left dl' (sq_nonneg s)]⟩
  have e : 1+576*s^2 ≤ exp (576*s^2) := by rw [add_comm];exact add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) e d).trans ?_
  rw [← exp_nat_mul]
  exact (exp_le_exp.mpr dlo).trans_eq (exp_log hy0)

#print axioms floor_depth
#print axioms large_cutoff
end
end RangeProof

