import Edge2StairPlan
namespace Edge2.Coarse.Stair
open Finset
open Real (exp)
noncomputable section
variable {n m d D L : ℕ} {r : Rates} {u v p : ℝ}
variable {h : History m n} {B : Board m n} {y : Vec n}
structure Config (r : Rates) (p u v : ℝ) (d D L : ℕ) : Prop where
  hr : OK r
  hp : Strict p
  hd : 0 < d
  hu : 0 < u
  gap : r.q*(1-v) > u
  barrier : u < L*v
  plan : Plan r d D L 0

def ok (r : Rates) (u : ℝ) (D : ℕ) (y : Vec n) (B : Board m n) :=
  thick r D B ∧ Dist y ∧ ∀ i, pay y (B i) ≤ u
def hazard (r : Rates) (p u v : ℝ) (D : ℕ) := p*decay r^D*(r.q*(1-v)-u)
def loss (r : Rates) (p u v : ℝ) (m D : ℕ) :=
  exp (-(m:ℝ)*r.p^D/8*hazard r p u v D)

theorem enough (c : Config r p u v d D L) (hB : density r h B ≠ 0)
    (cash : 2*risk d h < (m:ℝ)) (good : ok r u D y B) :
    m*r.p^D/8 ≤ countLight v D y h := by
  by_contra! few
  obtain ⟨T,tD,mass⟩ := grow c.hr c.hd hB good.1 cash few c.plan ∅ (by simp)
  have pos : 0 < (m:ℝ) := by
    have non : 0 ≤ risk d h := sum_nonneg fun i _ => countNN d (h i)
    linarith
  have ex : ∃ i, ∀ j ∈ T, B i j = true := by
    by_contra no
    have eq : common B T = 0 := sum_eq_zero fun i _ => flag_no (not_exists.mp no i)
    have e := good.1 T tD
    rw [eq] at e
    have hp := c.hr.hp.1
    exact (not_lt.mpr e) (by positivity)
  obtain ⟨i,hi⟩ := ex
  have le : (∑ j ∈ T, y j) ≤ pay y (B i) := by
    calc
      _ = ∑ j ∈ T, y j * bit (B i j) := sum_congr rfl fun j hj => by simp [hi j hj,bit]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => mul_nonneg (good.2.1.1 j) (by cases B i j <;> simp [bit]))
  rw [sum_empty,zero_add] at mass
  exact (not_lt.mpr (mass.trans (le.trans (good.2.2 i)))) c.barrier

theorem detect (c : Config r p u v d D L) (hh : ∀ i, Reach r p (h i))
    (hy : Dist y) (many : m*r.p^D/8 ≤ countLight v D y h) :
    E (density r h) (fun B => flag (ok r u D y B)) ≤ loss r p u v m D := by
  have hD := densityDist c.hr fun i => (hh i).1
  have le (B : Board m n) : flag (ok r u D y B) ≤ product (fun _ => safe u y) B := by
    by_cases g : ok r u D y B
    · rw [flag_yes g]
      unfold product safe
      apply le_of_eq
      symm
      exact prod_eq_one (fun i _ => flag_yes (g.2.2 i))
    rw [flag_no g]
    unfold product safe
    exact prod_nonneg (fun _ _ => flag_nn _)
  have first := hD.mono le
  rw [density,productE] at first
  have each (i : Fin m) : E (law r (h i)) (safe u y) ≤
      exp (-(hazard r p u v D)*flag (lightRow v D y (h i))) := by
    by_cases good : lightRow v D y (h i)
    · rw [flag_yes good,mul_one]
      have e := rowBound c.hr c.hp hy c.hu c.gap good.2 (hh i) good.1
      apply e.trans
      unfold hazard
      linarith [Real.add_one_le_exp (-(p*decay r^D*(r.q*(1-v)-u)))]
    rw [flag_no good,mul_zero,Real.exp_zero]
    have hP := lawDist (hh i).1 c.hr
    exact (hP.mono (fun x => flag_le (pay y x ≤ u))).trans_eq (hP.const 1)
  have all := prod_le_prod (s:=univ)
    (fun i _ => (lawDist (hh i).1 c.hr).nn (fun x => flag_nn (pay y x ≤ u)))
    (fun i _ => each i)
  rw [← Real.exp_sum,← mul_sum] at all
  apply (first.trans all).trans
  apply Real.exp_le_exp.mpr
  have nh : 0 < hazard r p u v D :=
    mul_pos (mul_pos c.hp.1 (pow_pos (decayOk c.hr).1 D)) (sub_pos.mpr c.gap)
  unfold countLight at many
  linarith only [mul_le_mul_of_nonneg_left many nh.le]

theorem terminal (y : Vec n) (c : Config r p u v d D L) (hh : ∀ i, Reach r p (h i)) :
    (m:ℝ) * E (density r h) (fun B => flag (ok r u D y B)) ≤
      m * loss r p u v m D + 2*risk d h := by
  have non : 0 ≤ risk d h := sum_nonneg (fun i _ => countNN d (h i))
  have mn : 0 ≤ (m:ℝ) := by positivity
  have hD := densityDist c.hr (fun i => (hh i).1)
  by_cases big : (m:ℝ) ≤ 2*risk d h
  · have e := hD.mono (fun B => flag_le (ok r u D y B))
    rw [hD.const] at e
    exact (mul_le_of_le_one_right mn e).trans
      (big.trans (le_add_of_nonneg_left (mul_nonneg mn (Real.exp_pos _).le)))
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ mn
  by_cases ex : ∃ B, density r h B ≠ 0 ∧ ok r u D y B
  · obtain ⟨B,hB,good⟩ := ex
    exact detect c hh good.2.1 (enough c hB (lt_of_not_ge big) good)
  have z : E (density r h) (fun B => flag (ok r u D y B)) = 0 := by
    apply sum_eq_zero
    intro B _
    by_cases hs : density r h B = 0
    · rw [hs,zero_mul]
    dsimp only
    rw [flag_no (fun g => ex ⟨B,hs,g⟩),mul_zero]
  exact z.le.trans (Real.exp_pos _).le
#print axioms terminal
end
end Edge2.Coarse.Stair