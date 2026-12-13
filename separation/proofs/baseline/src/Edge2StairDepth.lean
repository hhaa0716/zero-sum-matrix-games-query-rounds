import Edge2StairPlan
import Edge2CoarseGrowth

/-! The available total count of queried columns is expanded in reverse.
The last-stage capacity is t. A shorter plan has capacity O(log t).
This avoids making asymptotic estimates with variable iteration depth. -/
namespace Edge2.Coarse.Stair
open Filter Real
noncomputable section
variable {r : Rates} {d D L R t : ℕ}

def logN : ℕ → ℝ → ℝ
  | 0,x => x
  | k+1,x => logN k (log x)
theorem diverges (k : ℕ) : Tendsto (logN k) atTop atTop := by
  induction k with
  | zero => exact tendsto_id
  | succ k ih => exact ih.comp tendsto_log_atTop

theorem append (hr : OK r) (plan : Plan r d D L R) (ht : 0<t)
    (cost : 8*(d:ℝ) ≤ t*r.p^D) : Plan r d (D+t) (L+1) R := by
  induction plan with
  | @done R b =>
    exact .more ht (cost.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.hp.1.le hr.hp.2.le b) (by positivity))) (.done (by omega))
  | more ht' c _ ih => exact .more ht' c ih

theorem floorHalf {x : ℝ} (h : 4 ≤ x) :
    ∃ t : ℕ, 0<t ∧ x/4 ≤ (t:ℝ) ∧ (t:ℝ) ≤ x/2 := by
  let t := ⌊x/2⌋₊
  have lo : (t:ℝ) ≤ x/2 := Nat.floor_le (by linarith)
  have hi : x/2 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < (t:ℝ) := by linarith
  exact ⟨t,by exact_mod_cast hp,by linarith,lo⟩

theorem depth (hr : OK r) (L : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop, ∃ d D : ℕ,
      0<d ∧ d≤D ∧ (D:ℝ) ≤ b*x ∧ c*logN L x ≤ d ∧ Plan r d D (L+1) 0 := by
  induction L generalizing b with
  | zero =>
    refine ⟨b/32,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (32/b)] with x hx
    rw [div_le_iff₀ hb] at hx
    obtain ⟨d,hd,lo,hi⟩ := floorHalf (x:=b*x/8) (by linarith)
    refine ⟨d,8*d,hd,by omega,by push_cast;linarith,by rw [logN];linarith,?_⟩
    exact .more (t:=8*d) (by omega) (by simp) (.done (by omega))
  | succ l ih =>
    have ha := tensionGe r
    have ha0 : 0 < tension r := by linarith
    obtain ⟨c,hc,e⟩ := ih (1/(2*tension r)) (by positivity)
    refine ⟨c,hc,?_⟩
    filter_upwards [tendsto_log_atTop.eventually e,
      tendsto_log_atTop.eventually (growth (√b) (Real.sqrt_pos.mpr hb)),
      eventually_ge_atTop (4/b)] with x small g big
    obtain ⟨d,D,hd,hdd,hD,hl,plan⟩ := small
    have hx : 0 < x := lt_of_lt_of_le (by positivity) big
    rw [div_le_iff₀ hb] at big
    obtain ⟨t,ht,lo,hi⟩ := floorHalf (x:=b*x) (by linarith)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hD
    have up : (D:ℝ)*tension r ≤ log x/2 := by linarith
    have hlog : (D:ℝ) ≤ log x := by
      linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) D),g.1]
    have small' := g.2.2
    rw [Real.sq_sqrt hb.le] at small'
    have lh : |log r.p| ≤ tension r := by
      unfold tension
      linarith [abs_nonneg (log (drift r)),abs_nonneg (log (decay r))]
    have pd := (powSafe hr.hp.1 lh up).1
    have l1 := mul_le_mul lo pd (Real.exp_pos _).le (Nat.cast_nonneg t)
    rw [show b*x/4 * exp (-(log x/2)) = exp (log x/2)*b/4 by
      have f : x * exp (-(log x/2)) = exp (log x/2) := by
        conv_lhs => lhs;rw [← exp_log hx]
        rw [← exp_add];congr 1;ring
      rw [← f];ring] at l1
    have dd : (d:ℝ) ≤ D := by exact_mod_cast hdd
    have lt : 8*(d:ℝ) ≤ t*r.p^D := by linarith only [dd,hlog,small',l1]
    have ll : exp (log x/2) ≤ x :=
      (Real.exp_le_exp.mpr (show log x/2 ≤ log x by linarith [g.1])).trans_eq (Real.exp_log hx)
    refine ⟨d,D+t,hd,by omega,?_,hl,append hr plan ht lt⟩
    push_cast
    linarith only [hlog,small',mul_le_mul_of_nonneg_right ll hb.le,hi,mul_pos hb hx]
#print axioms depth
end
end Edge2.Coarse.Stair