import HybShared
import HybBase
namespace Matched.Center.Node
open Real Finset Posterior
noncomputable section
variable {n N L : ℕ} {ι : Type} [Fintype ι] {θ r H x : ℝ}
variable {S : Finset (Cell n)} {D : Node n} {i : Fin n} {v : Row n} {c : Cell n}

def bankW (D : Node n) (θ r : ℝ) (i : Fin n) (v : Row n) (S : Finset (Cell n)) :=
  D.bank θ r r (charge (Function.update v i r) S) +
  D.bank θ r (-r) (charge (Function.update v i (-r)) S)

theorem Ready.bankW_step (R : D.Ready i S) (scale : Scale θ r)
    (hc : c ∉ S) (hv : ∀ j, |v j| ≤ r) :
    (D.push θ i v c 1).bankW θ r i v (insert c S) +
    (D.push θ i v c (-1)).bankW θ r i v (insert c S) ≤ D.bankW θ r i v S := by
  have a : |r| ≤ r := (abs_of_pos scale.radius).le
  have d : |-r| ≤ r := by rwa [abs_neg]
  unfold bankW
  rw [add_add_add_comm,charge_ins _ hc,charge_ins _ hc]
  exact add_le_add (R.bankStep scale a hc hv _) (R.bankStep scale d hc hv _)

theorem Ready.bankW_nn (R : D.Ready i S) (scale : Scale θ r) (v : Row n) :
    0 ≤ D.bankW θ r i v S := by
  have a : |r| ≤ r := (abs_of_pos scale.radius).le
  exact add_nonneg (R.bank_nonneg scale a _) (R.bank_nonneg scale (by rwa [abs_neg] : |-r| ≤ r) _)

theorem Ready.bank_mul (R : D.Ready i S) (scale : Scale θ r)
    (hx : |x| ≤ r) {h : ℝ} (hmax : h ≤ H + (n:ℝ)*r^2) :
    D.mass θ x * exp (2*r^2*∑ j, (D.slope0 θ j)^2) ≤
      exp (1024*r^2*θ*(H+n*r^2))*D.bank θ r x h := by
  refine (R.tail scale hx 0).trans ?_
  unfold cap cost bank
  rw [mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (R.mass scale hx)
  apply exp_le_exp.mpr
  have := scale.pos
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 1024*r^2*θ)]

theorem Ready.bankW_mul (R : D.Ready i S) (scale : Scale θ r) (v : Row n)
    (hh : charge (Function.update v i 0) S ≤ H) :
    (D.mass θ r + D.mass θ (-r))*exp (2*r^2*∑ j, (D.slope0 θ j)^2) ≤
      exp (1024*r^2*θ*(H+n*r^2))*D.bankW θ r i v S := by
  have a : |r| ≤ r := (abs_of_pos scale.radius).le
  have d : |-r| ≤ r := by rwa [abs_neg]
  have aux (x : ℝ) (e : x^2 = r^2) :
      charge (Function.update v i x) S ≤ H + n*r^2 := by
    rw [charge_update v i x S,e]
    exact add_le_add hh (mul_le_mul_of_nonneg_right (reads_bounds i S).2 (sq_nonneg _))
  unfold bankW
  rw [add_mul,mul_add (exp _)]
  exact add_le_add (R.bank_mul scale a (aux _ rfl)) (R.bank_mul scale d (aux _ (neg_sq _)))

theorem Ready.weighted_end (R : D.Ready i S) (scale : Scale θ r) (hH : 0 < H)
    (v : Row n) (b : ι → ℝ) (p q : Law ι) (hb : ∀ k, |b k| ≤ r/2)
    (cancel : LeafCancel n L b p q r H) :
    |D.massW θ i v H S b p - D.massW θ i v H S b q| ≤
      32*(1/2:ℝ)^L * exp (1024*r^2*θ*(H+n*r^2)) * D.bankW θ r i v S +
      ((n:ℝ)*r^2/H)^4 * (D.avgMass θ b p + D.avgMass θ b q) := by
  obtain ⟨m0,mn⟩ := reads_bounds i S
  by_cases hh : charge (Function.update v i 0) S ≤ H
  · refine (R.massW_bound scale b p q v _ _ (fun x => charge_update v i x S)
      (charge_ge _ _) hh m0 mn cancel).trans ?_
    refine add_le_add ?_ le_rfl
    rw [mul_assoc (32 * _)]
    exact mul_le_mul_of_nonneg_left (R.bankW_mul scale v hh) (by positivity)
  · have he (x : ℝ) : H ≤ charge (Function.update v i x) S := by
      rw [charge_update v i x S]
      exact (le_of_not_ge hh).trans (le_add_of_nonneg_right (mul_nonneg m0 (sq_nonneg x)))
    rw [massW_zero D θ i v S b p hH he, massW_zero D θ i v S b q hH he,sub_zero,abs_zero]
    exact add_nonneg (mul_nonneg (by positivity) (R.bankW_nn scale v))
      (mul_nonneg (by positivity) (add_nonneg (R.avgMass_nn scale b hb p) (R.avgMass_nn scale b hb q)))

theorem Ready.testW_split (R : D.Ready i S) (scale : Scale θ r)
    (hv : ∀ j, |v j| ≤ r) (hH : 0 < H) (b : ι → ℝ) (hb : ∀ k, |b k| ≤ r/2)
    {l t : DT n} (hc : c ∉ S) (hl : Ok (insert c S) N l) (ht : Ok (insert c S) N t)
    (p : Law ι) :
    D.testW θ i v H S (.read c l t) b p =
      (D.push θ i v c 1).testW θ i v H (insert c S) l b p +
      (D.push θ i v c (-1)).testW θ i v H (insert c S) t b p := by
  unfold testW
  rw [← Law.add]
  congr 1
  funext k
  rw [weighted]
  exact R.split scale hv ((hb k).trans (by linarith [scale.radius])) hc
    (weighted_ok hl _ hH) (weighted_ok ht _ hH)

private theorem add_control {a b c d e f g i k u w : ℝ} (he : 0 ≤ e)
    (h₁ : a ≤ e * c + f * (g+i)) (h₂ : b ≤ e*d + f * (k+u)) (h₃ : c+d ≤ w) :
    a+b ≤ e*w + f * ((g+k)+(i+u)) := by
  refine (add_le_add h₁ h₂).trans ?_
  rw [add_add_add_comm, ←mul_add,←mul_add,add_add_add_comm g]
  exact add_le_add (mul_le_mul_of_nonneg_left h₃ he) le_rfl

/-- Weighted comparison on every capped binary tree, including variable-depth trees. -/
theorem estimate_weighted {t : DT n} (ok : Ok S N t)
    (R : D.Ready i S) (scale : Scale θ r) (hv : ∀ j, |v j| ≤ r)
    (hH : 0 < H) (b : ι → ℝ) (p q : Law ι) (hb : ∀ k, |b k| ≤ r/2)
    (cancel : LeafCancel n L b p q r H) :
    |D.testW θ i v H S t b p - D.testW θ i v H S t b q| ≤
      32*(1/2:ℝ)^L * exp (1024*r^2*θ*(H+n*r^2)) * D.bankW θ r i v S +
      ((n:ℝ)*r^2/H)^4 * (D.avgMass θ b p + D.avgMass θ b q) := by
  induction ok generalizing D with
  | @done S N z hz =>
    rw [testW_done _ scale,testW_done _ scale,←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (R.weighted_end scale hH v b p q hb cancel)
  | @read S N c l t hc hl ht il it =>
    have ae := il (R.pushOK scale hv c (abs_one : |(1:ℝ)| = 1))
    have be := it (R.pushOK scale hv c (by simp : |(-1:ℝ)| = 1))
    rw [R.testW_split scale hv hH b hb hc hl ht p,R.testW_split scale hv hH b hb hc hl ht q,
      add_sub_add_comm]
    have step := add_control (by positivity : 0 ≤ 32*(1/2:ℝ)^L * exp (1024*r^2*θ*(H+n*r^2))) ae be
      (R.bankW_step scale hc hv)
    rw [R.avgMass_split scale hc v b hb p,R.avgMass_split scale hc v b hb q] at step
    exact (abs_add_le _ _).trans step

#print axioms estimate_weighted
end
end Matched.Center.Node