import TunedOriginal

/-! A dimension-dependent 201-batch guarantee on every unit-payoff input.
For any fixed log power, the explicit budget is still near-linear. -/
namespace BinaryReduction.VanishingSlack
open CrossParameters Paper01 Paper01.Adaptive Paper01.NearModel Filter
open scoped Topology
noncomputable section

def slack (a n : ℕ) : ℝ := 1 / (100 * (2 * Real.log (2*(n:ℝ)))^a)
def target (a n : ℕ) : ℝ := 1/100 + slack a n

private theorem log_large {n : ℕ} (hn : 0 < n) : 1 ≤ 2 * Real.log (2*(n:ℝ)) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ)≤2*n)
  linarith [Real.log_two_gt_d9]

private theorem bounds (a n : ℕ) (hn : 0 < n) : 0 < slack a n ∧ slack a n ≤ 1/100 := by
  have h := one_le_pow₀ (log_large hn) (n:=a)
  unfold slack
  constructor
  · exact one_div_pos.mpr (by linarith)
  · apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100)
    linarith

private theorem aux_eq (a n : ℕ) (hn : 0<n) : TunedUpper.aux 100 (target a n) = slack a n := by
  unfold TunedUpper.aux target
  simp only [Nat.cast_ofNat, add_sub_cancel_left]
  rw [min_eq_right (by norm_num : (1/100:ℝ) ≤ 1), min_eq_right (bounds a n hn).2]

theorem query_budget (a n : ℕ) (hn : 0<n) :
    (Q n (slack a n) : ℝ) ≤ (30000 * 100^5 * (2:ℝ)^(5*a)) *
      n * Real.log (2*(n:ℝ))^(5*a+2) := by
  let ell := Real.log (2*(n:ℝ))
  obtain ⟨hs,hs'⟩ := bounds a n hn
  calc
    _ ≤ 30000*n*ell^2 / (slack a n)^5 := query_bound n hn _ hs (by linarith)
    _ = _ := by
      change 30000*n*ell^2 / (1 / (100*(2*ell)^a))^5 =
        30000*100^5*(2:ℝ)^(5*a)*n*ell^(5*a+2)
      simp only [one_div, inv_pow, div_inv_eq_mul, mul_pow, ← pow_mul, pow_add]
      rw [Nat.mul_comm a 5]
      ring

theorem nearlinear (a : ℕ) : NearLinear (fun n => (Q n (slack a n) : ℝ)) := by
  apply NearPolylog.polylog_nearlinear _ (5*a+2)
    (C:=30000 * 100^5 * (2:ℝ)^(5*a)) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn using query_budget a n hn

theorem vanishes {a : ℕ} (ha : 0 < a) : Tendsto (slack a) atTop (𝓝 0) := by
  have input : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have logInput : Tendsto (fun n : ℕ => 2*Real.log (2*(n:ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp input).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have powers : Tendsto (fun n : ℕ => (2*Real.log (2*(n:ℝ)))^a) atTop atTop :=
    (tendsto_pow_atTop ha.ne').comp logInput
  have inv : Tendsto (fun n : ℕ => (100 * (2*Real.log (2*(n:ℝ)))^a)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (powers.const_mul_atTop (by norm_num : (0:ℝ)<100))
  exact inv.congr (fun n => (one_div _).symm)

/-- The same output meets both error tests on a common event for every
rational unit-payoff game. The transcript and hard cap use the actual
entry rule, even on the failed random tapes. -/
theorem joint (a n : ℕ) [NeZero n] :
    let u := slack a n
    ∃ (ask : CrossMain.Seed n u → Rule (CrossMain.Cell n) ℚ)
      (read : CrossMain.Seed n u → Transcript (CrossMain.Cell n) ℚ → CrossTrimmedRun.Report n),
    ∀ A : CrossMain.Matrix n, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      (∀ z : CrossMain.Seed n u, let tr := run (ask z) (fun _ p => A p.1 p.2) 201
        tr.length = 201 ∧ queryCount tr ≤ Q n u) ∧
      (2/3:ℝ) ≤ (CrossCoins.law n (m n u)).real
        {z | CrossMain.Good A (target a n)
          (read z (run (ask z) (fun _ p => A p.1 p.2) 201))} := by
  have hs : 1/(100:ℕ) < target a n := by
    change (1:ℝ)/100 < 1/100 + slack a n
    linarith [(bounds a n (NeZero.pos n)).1]
  dsimp only
  rw [← aux_eq a n (NeZero.pos n)]
  exact TunedUpper.complete n 100 (by decide) (target a n) hs

#print axioms nearlinear
#print axioms vanishes
#print axioms joint
end
end BinaryReduction.VanishingSlack
