import BaseT

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b c H : ℝ} {i : Fin n} {v : Row n} {k : Cell n}
variable {D : Node n} {t : DT n}


private theorem hellInc {w y : ℝ} (hw : Valid w) (H : Scale θ r) (hy : |y| ≤ r) :
    prob θ w y * (pot θ (nextW θ w y)-pot θ w) +
    prob θ w (-y) * (pot θ (nextW θ w (-y))-pot θ w) ≤ 16 * y^2 * θ := by
  have e := step (a := 1) (by norm_num) le_rfl H.pos H.small hw
    (le_refl |y|) (hy.trans H.short)
  simp only [one_mul,sq_abs] at e
  have p := (kernel H.pos H.small hw hy H.short).1
  have q := (kernel H.pos H.small hw (by rwa [abs_neg] : |-y| ≤ r) H.short).1
  have one : prob θ w y + prob θ w (-y) = 1 := by unfold prob;ring
  let a := pot θ (nextW θ w y)-pot θ w
  let d := pot θ (nextW θ w (-y))-pot θ w
  let z := 16 * y^2 * θ
  have f (u : ℝ) : u-z+1 ≤ exp (u-z) := Real.add_one_le_exp _
  have h1 := mul_le_mul_of_nonneg_left (f a) p
  have h2 := mul_le_mul_of_nonneg_left (f d) q
  have h3 : prob θ w y * exp (a-z) + prob θ w (-y) * exp (d-z) ≤ 1 := by
    rw [Real.exp_sub a z,Real.exp_sub d z,← mul_div_assoc (prob θ w y) (exp a) (exp z),← mul_div_assoc (prob θ w (-y)) (exp d) (exp z),← add_div]
    exact (div_le_one (exp_pos _)).mpr e
  change prob θ w y * a + prob θ w (-y) * d ≤ z
  linear_combination h1 + h2 + h3 - (1-z) * one

theorem hellDriftBase (R : D.Ready i S) (H : Scale θ r) (hv : ∀ j, |v j| ≤ r)
    (hx : |x| ≤ r) (hk : k ∉ S) :
    (D.push θ i v k 1).mass θ x * total θ ((D.push θ i v k 1).w θ x) +
    (D.push θ i v k (-1)).mass θ x * total θ ((D.push θ i v k (-1)).w θ x) ≤
    D.mass θ x * (total θ (D.w θ x) + 16 * (Function.update v i x k.1)^2 * θ) := by
  obtain ⟨p,w⟩ := R.pos H hx k.2
  have d := hellInc w H (Node.updated hv hx i k.1)
  have one : prob θ (D.w θ x k.2) (Function.update v i x k.1) +
      prob θ (D.w θ x k.2) (-(Function.update v i x k.1)) = 1 := by unfold prob; ring
  have l := R.jump hk θ x v 1
  have t := R.jump hk θ x v (-1)
  rw [l.massEq p,t.massEq p,l.totalEq p,t.totalEq p,one_mul,neg_one_mul,
      mul_assoc,mul_assoc (D.mass θ x),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (R.mass H hx)
  linear_combination d + total θ (D.w θ x) * one

end
end Matched.Center

