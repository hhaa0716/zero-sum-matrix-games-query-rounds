import Edge2CoarseRow
namespace Edge2.Coarse
open Finset
noncomputable section
variable {n m d : ℕ} {q : Rates} {a : State n} {j : Fin n} {p : ℝ} {h : History m n}

def risk (d : ℕ) (h : History m n) := ∑ i, count d (h i)
def success (q : Rates) (d : ℕ) (y : Vec n) (B : Board m n) :=
  flag ((Dist y ∧ Spread d y) ∧ ∀ i, pay y (B i) ≤ threshold q)
theorem densityDist (hq : OK q) (hh : ∀ i, Good (h i)) : Dist (density q h) :=
  productDist (fun i => lawDist (hh i) hq)
theorem countNN (d : ℕ) (a : State n) : 0 ≤ count d a := by unfold count; positivity
theorem expRow {y : Vec n} (hy : Dist y ∧ Spread d y) (hd : 0 < d)
    (hq : OK q) (hp : Strict p) (ha : Reach q p a) :
    E (law q a) (safe q y) ≤ Real.exp (delta q p d*(count d a-1)) := by
  have pos := deltaPos hq hp d
  apply le_trans _ (Real.add_one_le_exp _)
  by_cases cheap : count d a < 1
  · have small : a.seen.card ≤ d := by
      unfold count at cheap
      rw [div_lt_iff₀ (by positivity),one_mul] at cheap
      exact Nat.le_of_lt (by exact_mod_cast cheap)
    apply (rowBound hq hp hy.1 hy.2 ha small).trans
    nlinarith [countNN d a]
  · have hd' := lawDist ha.1 hq
    have h1 := hd'.mono (fun x => flag_le (pay y x ≤ threshold q))
    rw [hd'.const] at h1
    exact h1.trans (le_add_of_nonneg_left (mul_nonneg pos.le (sub_nonneg.mpr (le_of_not_gt cheap))))

theorem nextReach (hq : OK q) (hp : Strict p) (hh : ∀ i, Reach q p (h i))
    {i : Fin m} (fresh : j ∉ (h i).seen) (b : Bool) (k : Fin m) :
    Reach q p (advance q h i j b k) := by
  by_cases e : k=i
  · subst k;rw [advance,Function.update_self];exact extend hq hp (hh i) fresh b
  rw [advance,Function.update_of_ne e]
  exact hh k

theorem riskStep (q : Rates) (d : ℕ) {i : Fin m} (fresh : j ∉ (h i).seen) (b : Bool) :
    risk d (advance q h i j b) = risk d h + 1/d := by
  unfold risk
  rw [← sum_erase_add _ (fun k => count d (advance q h i j b k)) (mem_univ i),
      ← sum_erase_add _ (fun k => count d (h k)) (mem_univ i),add_assoc]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl; intro k hk; rw [advance,Function.update_of_ne (mem_erase.mp hk).1]
  · simp [advance,count,push,card_insert_of_notMem fresh,add_div]

theorem factored {y : Vec n} (hy : Dist y ∧ Spread d y) (q : Rates) :
    success (m:=m) q d y = product (fun _ => safe q y) := by
  funext B
  unfold success product safe
  by_cases e : ∀ i, pay y (B i) ≤ threshold q
  · rw [flag_yes ⟨hy,e⟩]
    exact (prod_eq_one fun i _ => flag_yes (e i)).symm
  · rw [flag_no (fun a => e a.2)]
    push Not at e
    obtain ⟨i,hi⟩ := e
    exact (prod_eq_zero (mem_univ i) (flag_no (not_le.mpr hi))).symm

theorem terminal (y : Vec n) (hd : 0 < d) (hq : OK q) (hp : Strict p)
    (hh : ∀ i, Reach q p (h i)) :
    (m:ℝ) * E (density q h) (success q d y) ≤
      m * Real.exp (-(m:ℝ)*delta q p d/2) + 2*risk d h := by
  have non : 0 ≤ risk d h := sum_nonneg (fun i _ => countNN d (h i))
  have mn : 0 ≤ (m:ℝ) := by positivity
  have hD := densityDist hq (fun i => (hh i).1)
  by_cases big : m ≤ 2*risk d h
  · have le := hD.mono (fun B => flag_le ((Dist y ∧ Spread d y) ∧ ∀ i, pay y (B i) ≤ threshold q))
    rw [hD.const] at le
    have he : E (density q h) (success q d y) ≤ 1 := le
    exact (mul_le_of_le_one_right mn he).trans (big.trans (le_add_of_nonneg_left (by positivity)))
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ mn
  by_cases hy : Dist y ∧ Spread d y
  · rw [factored hy,density,productE]
    have e := prod_le_prod (s:=univ)
      (fun i _ => (lawDist (hh i).1 hq).nn (fun x => flag_nn (pay y x ≤ threshold q)))
      (fun i _ => expRow hy hd hq hp (hh i))
    rw [← Real.exp_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at e
    refine e.trans (Real.exp_le_exp.mpr ?_)
    unfold risk at big
    nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge big) (deltaPos hq hp d).le]
  · have e : success (m:=m) q d y = fun _ => 0 := by
      funext B
      exact flag_no fun h => hy h.1
    rw [e,hD.const];positivity


#print axioms terminal
end
end Edge2.Coarse
