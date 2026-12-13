import Edge2Potential

/-! Terminal event. The product bound is applied conditional on the
transcript alone. Neither geometric good event is conditioned on. -/
namespace Edge2
open Finset
noncomputable section
variable {n m d : ℕ} {a : State n} {s u : ℝ} {h : History m n}
def success (s : ℝ) (d : ℕ) (y : Vec n) (B : Board m n) :=
  flag (Spread d y ∧ ∀ i, Fit s y (B i))
theorem densityDist (hs : 0 < s) (hs' : s ≤ 1/32) (hh : ∀ i, Good (h i)) :
    Dist (density (bias s) h) :=
  productDist (fun i => lawDist (hh i) (regBias hs hs'))

theorem cheap (hd : 0 < d) (hu : 0 ≤ u) (ha : Good a)
    (hp : penalty s u d a < 1) :
    a.seen.card ≤ d ∧ u ≤ a.rho ∧ a.rho ≤ 1/2 := by
  have h0 := ha.1
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have lo := lowNN s hu ha d
  have n0 : 0 ≤ (a.seen.card:ℝ)/d := by positivity
  unfold penalty at hp
  have small : (a.seen.card:ℝ)/d < 1 := by linarith
  rw [div_lt_iff₀ hd',one_mul] at small
  have hc : a.seen.card ≤ d := Nat.le_of_lt (by exact_mod_cast small)
  refine ⟨hc,?_,by linarith⟩
  have lt : low s u d a < 1 := by linarith
  rw [low,if_pos hc,div_lt_iff₀ h0,one_mul] at lt
  exact (le_mul_of_one_le_right hu (one_le_pow₀ (by unfold drift;nlinarith [sq_nonneg s]))).trans lt.le

theorem expRow {y : Vec n} (hy : Spread d y) (hd : 0 < d)
    (hs : 0 < s) (hs' : s ≤ 1/32) (hu : 0 ≤ u) (ha : Good a) :
    E (law (bias s) a) (fits s y) ≤ Real.exp (u/24*(penalty s u d a-1)) := by
  apply le_trans _ (Real.add_one_le_exp _)
  by_cases hp : penalty s u d a < 1
  · obtain ⟨hc,lo,hi⟩ := cheap hd hu ha hp
    apply (rowBound hy hs hs' hc ha lo hi).trans
    nlinarith [mul_nonneg hu (penNN s hu ha d)]
  · have hd' := lawDist ha (regBias hs hs')
    have h1 := hd'.mono (fun x => flag_le (Fit s y x))
    rw [hd'.const] at h1
    exact h1.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
      (sub_nonneg.mpr (le_of_not_gt hp))))

theorem factored {y : Vec n} (hy : Spread d y) (s : ℝ) :
    success (m:=m) s d y = product (fun _ => fits s y) := by
  funext B
  unfold success product fits
  by_cases e : ∀ i, Fit s y (B i)
  · rw [flag_yes ⟨hy,e⟩]
    exact (prod_eq_one fun i _ => flag_yes (e i)).symm
  · rw [flag_no (fun a => e a.2)]
    push Not at e
    obtain ⟨i,hi⟩ := e
    exact (prod_eq_zero (mem_univ i) (flag_no hi)).symm

theorem terminal (y : Vec n) (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1/32)
    (hu : 0 ≤ u) (hh : ∀ i, Good (h i)) :
    (m:ℝ) * E (density (bias s) h) (success s d y) ≤
      m * Real.exp (-(m:ℝ)*u/48) + 2*risk s u d h := by
  have non : 0 ≤ risk s u d h := sum_nonneg (fun i _ => penNN s hu (hh i) d)
  have mn : 0 ≤ (m:ℝ) := by positivity
  have hD := densityDist hs hs' hh
  by_cases big : m ≤ 2*risk s u d h
  · have le := hD.mono (fun B => flag_le (Spread d y ∧ ∀ i, Fit s y (B i)))
    rw [hD.const] at le
    have he : E (density (bias s) h) (success s d y) ≤ 1 := le
    exact (mul_le_of_le_one_right mn he).trans (big.trans (le_add_of_nonneg_left (by positivity)))
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ mn
  by_cases hy : Spread d y
  · rw [factored hy,density,productE]
    have e := prod_le_prod (s:=univ)
      (fun i _ => (lawDist (hh i) (regBias hs hs')).nn (fun x => flag_nn (Fit s y x)))
      (fun i _ => expRow hy hd hs hs' hu (hh i))
    rw [← Real.exp_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at e
    refine e.trans (Real.exp_le_exp.mpr ?_)
    unfold risk at big
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge big) hu]
  · have e : success (m:=m) s d y = fun _ => 0 := by
      funext B
      exact flag_no fun h => hy h.1
    rw [e,hD.const];positivity

#print axioms terminal
end
end Edge2
