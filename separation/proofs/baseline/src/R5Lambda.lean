import R5Sharp
import R5Outer

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}



/-- Uniform leading constant for s→0, q→∞ and log q = o(log n).
No hidden rate condition is imposed on the three convergences. -/
theorem sharp_lower {ε : ℝ} (e : 0<ε) :
    ∃ η K : ℝ, 0<η ∧ 1≤K ∧
    ∀ (n : ℕ) [NeZero n] (D : InputClass) (task : Task) (s q : ℝ),
    1 < (n:ℝ) → 0<s → K≤q → max s (alpha n q) ≤ η →
    ∀ R, admits n D task s R (n*q) → 2-ε ≤ R*max s (alpha n q) := by
  let d := min (ε/4) (1/4)
  have dp : 0<d := by unfold d;positivity
  have de : d≤ε/4 := min_le_left ..
  have d1 : d≤1/4 := min_le_right ..
  let K := max 1 (max (1/d) (exp (log 1001/d)))
  refine ⟨d,K,dp,le_max_left ..,?_⟩
  intro n nz D task s q hn sp hq hsmall R alg
  let l := max s (alpha n q)
  have lp : 0<l := sp.trans_le (le_max_left ..)
  have a : s ≤ l := le_max_left ..
  have h : l ≤ d := hsmall
  obtain ⟨q1,b,c⟩ := (show 1≤q ∧ 1/d≤q ∧ exp (log 1001/d)≤q by simpa only [K,max_le_iff] using hq)
  have qp : 0<q := by linarith
  have np : 0<(n:ℝ) := by linarith
  have Np := log_pos hn
  have qN : log q ≤ l*log n := (div_le_iff₀ Np).mp (show alpha n q ≤ l from le_max_right ..)
  let r := ⌊(1-d)/l⌋₊
  have x : 1 ≤ (1-d)/l := (le_div_iff₀ lp).mpr (by linarith)
  have rp : 0<r := Nat.floor_pos.mpr x
  have rl : (r:ℝ)*l ≤ 1-d := (le_div_iff₀ lp).mp (Nat.floor_le (zero_le_one.trans x))
  have rl1 : 1-d < ((r:ℝ)+1)*l := (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one ((1-d)/l))
  have rs := (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) r)).trans rl
  let z := ⌈1000*q⌉₊
  have z0 : 1000*q ≤ z := Nat.le_ceil _
  have zp : 0<(z:ℝ) := by linarith
  let : NeZero z := ⟨(Nat.cast_pos.mp zp).ne'⟩
  have fit : z^r ≤ n := by
    have z1 : (z:ℝ) ≤ 1001*q := by
      unfold z;linarith [Nat.ceil_lt_add_one (by positivity : 0≤1000*q)]
    have lb : log 1001 ≤ d*log q := by
      linarith only [(div_le_iff₀ dp).mp ((le_log_iff_exp_le qp).mpr c)]
    have z2 : log z ≤ (1+d)*(l*log n) := by
      have v := log_le_log zp z1
      rw [log_mul (by norm_num) qp.ne'] at v
      linarith only [v,lb,mul_le_mul_of_nonneg_left qN (by linarith : 0≤1+d)]
    suffices (z:ℝ)^r ≤ n by exact_mod_cast this
    rw [←log_le_log_iff (by positivity) np,log_pow]
    apply le_trans (mul_le_mul_of_nonneg_left z2 (Nat.cast_nonneg _))
    have g := mul_le_mul_of_nonneg_right rl (by positivity : 0≤(1+d)*log n)
    linarith only [g,mul_nonneg (sq_nonneg d) Np.le]
  have tail : 2 ≤ (1-r*s)*z := by
    have b1 := (div_le_iff₀ dp).mp b
    linarith only [b1,mul_le_mul_of_nonneg_left z0 dp.le,
      mul_le_mul_of_nonneg_right rs zp.le]
  obtain ⟨Ω,m,μ,pr,run⟩ := alg
  let := m
  let := pr
  have k := sharp_core fit rp (by linarith) tail q1 z0 run
  have k1 : 2*(r:ℝ) ≤ R := by exact_mod_cast k
  change 2-ε ≤ R*l
  linarith only [mul_le_mul_of_nonneg_right k1 lp.le,rl1,h,de]

#print axioms sharp_lower

end
end RoundBudget

