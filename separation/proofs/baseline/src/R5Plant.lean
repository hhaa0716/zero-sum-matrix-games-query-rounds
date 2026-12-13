import R5Cylinder

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {U : Finset (Cell n)} {i j : Fin n} {A : Board n}
def weak (n : ℕ) (p : ℝ) := Law.joint fun _ : Cell n => coin p
def change (p : ℝ) (E : Cell n → Prop) [DecidablePred E] := Law.joint fun c => coin (if E c then 1 else p)
def plant (p : ℝ) (i : Fin n) := change p (fun c => c.1=i)
def mult (p : ℝ) (b : Bool) : ℝ := if b then p⁻¹ else 0
def factor (p : ℝ) (i : Fin n) (U : Finset (Cell n)) (A : Board n) :=
  ∏ c ∈ U, if c.1=i then mult p (A c) else 1
def count (i : Fin n) (U : Finset (Cell n)) :=
  (U.filter (fun c => c.1=i)).card

theorem count_sum (U : Finset (Cell n)) : ∑ i, count i U = U.card := by
  unfold count
  simpa [filter_eq'] using card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=U) (t:=univ)
    (fun _ _ => mem_univ _) |>.symm

theorem coin_bias (hp : 0<p) (hu : p≤1) (b : Bool) :
    (coin 1).wt b = (coin p).wt b * mult p b := by
  cases b <;> simp [coin,mult,max_eq_right hp.le,min_eq_right hu,mul_inv_cancel₀ hp.ne']

theorem factor_nn (hp : 0<p) (i : Fin n) (U : Finset (Cell n)) (A : Board n) :
    0 ≤ factor p i U A := by
  apply prod_nonneg
  intro c _
  unfold mult
  split_ifs <;> positivity

theorem factor_le (hp : 0<p) (i : Fin n) (U : Finset (Cell n)) (A : Board n) :
    factor p i U A ≤ p⁻¹ ^ (count i U) := by
  unfold factor count
  rw [←prod_filter]
  refine le_trans ?_ (prod_const (s:=U.filter (fun c => c.1=i)) (b:=p⁻¹)).le
  apply prod_le_prod
  · intro c _;unfold mult;split <;> positivity
  · intro c _;unfold mult;split <;> simp [hp.le]

theorem plant_E (hp : 0<p) (hu : p≤1) (ask : RuleB n) (k : ℕ) (i : Fin n) (f : Hist n → ℝ) :
    (plant p i).E (fun A => f (history ask k A)) =
    (weak n p).E (fun A => factor p i (addresses (history ask k A)) A * f (history ask k A)) := by
  refine (history_cyl ask k).ratio (fun _ => coin p) (fun c => coin (if c.1=i then 1 else p))
    (fun c b => if c.1=i then mult p b else 1) ?_ f
  intro c b
  by_cases e : c.1=i
  · simpa only [if_pos e] using coin_bias hp hu b
  simp [e]

theorem dual_E (hp : 0<p) (hu : p≤1) (ask : RuleB n) (k : ℕ) (ij : i≠j) :
    (weak n p).E (fun A =>
      factor p i (addresses (history ask k A)) A * factor p j (addresses (history ask k A)) A) = 1 := by
  let g := fun c : Cell n => coin (if c.1=i ∨ c.1=j then 1 else p)
  let z := fun (c : Cell n) b =>
    (if c.1=i then mult p b else 1) * (if c.1=j then mult p b else 1)
  have d (c : Cell n) (b) : (g c).wt b = (coin p).wt b * z c b := by
    by_cases a : c.1=i
    · simp [g,z,a,ij,coin_bias hp hu b]
    by_cases h : c.1=j
    · simp [g,z,h,Ne.symm ij,coin_bias hp hu b]
    simp [g,z,h,a]
  have u := (history_cyl ask k).ratio (fun _ => coin p) g z d (fun _ => 1)
  simpa only [Law.const,mul_one,z,prod_mul_distrib,weak,factor] using u.symm

theorem factor_unit (hp : 0<p) (hu : p≤1) (ask : RuleB n) (k : ℕ) (i : Fin n) :
    (weak n p).E (fun A => factor p i (addresses (history ask k A)) A) = 1 := by
  simpa only [Law.const,mul_one] using (plant_E hp hu ask k i (fun _ => 1)).symm

#print axioms plant_E
#print axioms dual_E
#print axioms factor_unit
end
end RoundBudget

