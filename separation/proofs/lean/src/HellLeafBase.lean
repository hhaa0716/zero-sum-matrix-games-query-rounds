import BaseT

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b c H : ℝ} {i : Fin n} {v : Row n} {k : Cell n}
variable {D : Node n} {t : DT n}


private theorem hellProd {f g z : Fin n → ℝ} (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (hz : ∀ j, 0 ≤ z j) (lo : ∀ j, g j * (1-z j) ≤ f j)
    (hi : ∀ j, f j ≤ g j) (T : Finset (Fin n)) :
    (∏ j ∈ T, g j) * (1 - ∑ j ∈ T, z j) ≤ ∏ j ∈ T, f j := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    rw [prod_insert hj,prod_insert hj,sum_insert hj]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (hf j))
    have gp := prod_nonneg (s:=T) (f:=g) (fun j _ => hg j)
    have zp := sum_nonneg (s:=T) (f:=z) (fun j _ => hz j)
    have a := mul_le_mul_of_nonneg_left (lo j) gp
    have d := mul_le_mul_of_nonneg_left (hi j) (mul_nonneg gp zp)
    linear_combination a + d

private theorem hellNums {B C M Z : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hz : 0 ≤ Z) (he : M^2 * (1-Z) ≤ B*C) :
    0 ≤ B+C-2*M+2*M*Z ∧ B ≤ 2*C+2*(B+C-2*M+2*M*Z) := by
  by_cases h : 0 ≤ 1-Z
  · have t : (M*(1-Z))^2 ≤ B*C := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (show (1-Z)^2 ≤ 1-Z by nlinarith) (sq_nonneg M)).trans he
    have ht : 0 ≤ M*(1-Z) := mul_nonneg hm h
    have a : 2*(M*(1-Z)) ≤ B+C := by
      by_contra! e
      have u := mul_self_lt_mul_self (show 0 ≤ B+C by positivity) e
      nlinarith only [u,t,sq_nonneg (B-C)]
    have d : 4*(M*(1-Z)) ≤ B+4*C := by
      by_contra! e
      have u := mul_self_lt_mul_self (show 0 ≤ B+4*C by positivity) e
      nlinarith only [u,t,sq_nonneg (B-4*C)]
    constructor <;> linarith only [a,d]
  · have a := mul_nonpos_of_nonneg_of_nonpos hm (le_of_not_ge h)
    constructor <;> linarith

private theorem hellPoint (R : D.Ready i S) (K : Scale θ r) (hb : |b| ≤ r) (hc : |c| ≤ r)
    (j : Fin n) :
    (D.term θ ((b+c)/2) j)^2 * (1-(b-c)^2*(D.slope0 θ j)^2) ≤
      D.term θ b j * D.term θ c j ∧
    D.term θ b j * D.term θ c j ≤ (D.term θ ((b+c)/2) j)^2 := by
  have h := (R.pos K (by simpa using K.radius.le : |(0:ℝ)| ≤ r) j).1
  have m : |(b+c)/2| ≤ r := by
    rw [abs_le] at hb hc ⊢
    constructor <;> linarith
  have e : D.term θ b j * D.term θ c j =
      (D.term θ ((b+c)/2) j)^2 - (b-c)^2*(D.slope0 θ j)^2*(D.term θ 0 j / 2)^2 := by
    rw [Node.term0 h b,Node.term0 h c,Node.term0 h ((b+c)/2)]
    ring
  have l : D.term θ 0 j / 2 ≤ D.term θ ((b+c)/2) j := by
    rw [Node.term0 h ((b+c)/2),div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ h.le
    have a : |(b+c)/2 * D.slope0 θ j| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (R.coeff K j)).trans m
    linarith [(abs_le.mp a).1,K.short]
  have p := pow_le_pow_left₀ (show 0 ≤ D.term θ 0 j / 2 by positivity) l 2
  rw [e]
  constructor
  · linear_combination mul_le_mul_of_nonneg_left p
      (show 0 ≤ (b-c)^2*(D.slope0 θ j)^2 by positivity)
  · exact sub_le_self _ (by positivity)

theorem hellLeafBase (R : D.Ready i S) (K : Scale θ r) (hb : |b| ≤ r) (hc : |c| ≤ r) :
    0 ≤ D.mass θ b + D.mass θ c - 2 * D.mass θ ((b+c)/2) +
    2 * (b-c)^2 * D.mass θ ((b+c)/2) * (∑ j, (D.slope0 θ j)^2) ∧
    D.mass θ b ≤ 2 * D.mass θ c + 2 * (D.mass θ b + D.mass θ c - 2 * D.mass θ ((b+c)/2) +
    2 * (b-c)^2 * D.mass θ ((b+c)/2) * (∑ j, (D.slope0 θ j)^2)) := by
  have m : |(b+c)/2| ≤ r := by
    rw [abs_le] at hb hc ⊢
    constructor <;> linarith
  have t := hellProd
    (f:=fun j => D.term θ b j * D.term θ c j)
    (g:=fun j => (D.term θ ((b+c)/2) j)^2)
    (z:=fun j => (b-c)^2*(D.slope0 θ j)^2)
    (fun j => mul_nonneg (R.pos K hb j).1.le (R.pos K hc j).1.le)
    (fun j => sq_nonneg _) (fun j => by positivity)
    (fun j => (hellPoint R K hb hc j).1) (fun j => (hellPoint R K hb hc j).2) univ
  rw [prod_mul_distrib,prod_pow,← mul_sum] at t
  have ge : (D.mass θ ((b+c)/2))^2 * (1 - (b-c)^2 * ∑ j, (D.slope0 θ j)^2) ≤
      D.mass θ b * D.mass θ c := by
    unfold Node.mass
    linear_combination (D.d)^2 * t
  obtain ⟨a,d⟩ := hellNums (R.mass K hb) (R.mass K hc) (R.mass K m)
    (show 0 ≤ (b-c)^2 * ∑ j, (D.slope0 θ j)^2 by positivity) ge
  constructor <;> linarith only [a,d]

end
end Matched.Center

