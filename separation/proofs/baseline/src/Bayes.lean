import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Section 6. One fresh read under fixed row parameters. The coordinate
w is the posterior mark probability and b is the signed bias on that read.
The minus branch is obtained by replacing b with -b. -/
namespace Posterior
open Real
noncomputable section

def p (w b : ℝ) := (1+w*b)/2
def post (w b : ℝ) := w*(1+b)/(1+w*b)
def phi (θ w : ℝ) := (w-θ)^2/(w+θ)
def slope (θ w : ℝ) := 1 - 4*θ^2/(w+θ)^2
def pot (θ w : ℝ) := log (1+phi θ w)
def Valid (w : ℝ) := 0 ≤ w ∧ w ≤ 1

variable {w b z θ r : ℝ}

theorem kernel (hw : Valid w) (hb : |b| ≤ r) (hr : r ≤ 1/2) :
    0 ≤ p w b ∧ Valid (post w b) ∧ |post w b-w| ≤ 2*r*w ∧
    p w b * post w b = w*(1+b)/2 := by
  obtain ⟨hw0,hw1⟩ := hw
  have hb0 := (abs_le.mp hb).1
  have hr0 := (abs_nonneg b).trans hb
  have hd : 1/2 ≤ 1+w*b := by nlinarith [mul_le_mul_of_nonneg_left hb0 hw0]
  have hd' : 0 < 1+w*b := by linarith
  have he : post w b - w = w*(1-w)*b/(1+w*b) := by unfold post; field_simp; ring
  refine ⟨by unfold p; positivity, ⟨?_,?_⟩,?_,?_⟩
  · exact div_nonneg (mul_nonneg hw0 (by linarith)) hd'.le
  · unfold post
    exact (div_le_iff₀ hd').mpr (by nlinarith)
  · rw [he,abs_div,abs_mul,abs_of_nonneg (mul_nonneg hw0 (sub_nonneg.mpr hw1)),
      abs_of_pos hd']
    apply (div_le_iff₀ hd').mpr
    calc
      _ ≤ w*1*r := by gcongr; linarith
      _ = 2*r*w*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  · unfold post p
    field_simp

theorem phi_nonneg (hθ : 0 < θ) (hw : Valid w) : 0 ≤ phi θ w :=
  div_nonneg (sq_nonneg _) (add_pos_of_nonneg_of_pos hw.1 hθ).le

theorem drift (hθ : 0 < θ) (hw : Valid w) (hz : Valid z)
    (jump : |z-w| ≤ 2*r*w) :
    phi θ z - phi θ w - slope θ w * (z-w) =
      4*θ^2*(z-w)^2/((w+θ)^2*(z+θ)) ∧
    phi θ z - phi θ w - slope θ w * (z-w) ≤ 16*r^2*θ := by
  have hw0 := hw.1
  have hz0 := hz.1
  have h1 : 0 < w+θ := by positivity
  have h2 : 0 < z+θ := by positivity
  have eq : phi θ z - phi θ w - slope θ w * (z-w) =
      4*θ^2*(z-w)^2/((w+θ)^2*(z+θ)) := by
    unfold phi slope
    field_simp
    ring
  refine ⟨eq,?_⟩
  rw [eq, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*θ^2*(2*r*w)^2 := by
      rw [← sq_abs (z-w)]
      gcongr
    _ = 16*r^2*θ*(w^2*θ) := by ring
    _ ≤ _ := by gcongr <;> linarith

theorem spread (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hw : Valid w) :
    (w-θ)^2 ≤ 4*pot θ w := by
  have hp := phi_nonneg hθ hw
  have h1 : 0 < w+θ := add_pos_of_nonneg_of_pos hw.1 hθ
  obtain ⟨hw0,hw1⟩ := hw
  have hu : phi θ w ≤ 1 := by
    unfold phi
    apply (div_le_iff₀ h1).mpr
    nlinarith [mul_nonneg hw0 hθ.le]
  have hh : 0 < 1+phi θ w := by positivity
  have ll := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv] at ll
  have hmid : phi θ w ≤ 2 * log (1+phi θ w) := by
    have hh' : 1 - log (1+phi θ w) ≤ (1+phi θ w)⁻¹ := by linarith
    rw [← one_div,le_div_iff₀ hh] at hh'
    have hn := Real.log_nonneg (show 1 ≤ 1+phi θ w by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hu hn]
  have id : (w-θ)^2 = phi θ w * (w+θ) := (div_mul_cancel₀ _ h1.ne').symm
  unfold pot
  nlinarith [mul_le_mul_of_nonneg_left (show w+θ ≤ 2 by linarith) hp]

theorem meanPhi (hθ : 0 < θ) (hw : Valid w) (hb : |b| ≤ r) (hr : r ≤ 1/2) :
    p w b * phi θ (post w b) + p w (-b) * phi θ (post w (-b)) ≤
      phi θ w + 16*r^2*θ := by
  obtain ⟨hp,hv,hj,e⟩ := kernel hw hb hr
  obtain ⟨hp',hv',hj',e'⟩ := kernel hw (b:=-b) (by rwa [abs_neg]) hr
  have hd := mul_le_mul_of_nonneg_left (drift hθ hw hv hj).2 hp
  have hd' := mul_le_mul_of_nonneg_left (drift hθ hw hv' hj').2 hp'
  have one : p w b + p w (-b) = 1 := by unfold p; ring
  linear_combination hd + hd' + slope θ w * e + slope θ w * e' +
    (phi θ w + 16*r^2*θ - slope θ w * w) * one

theorem tangent {a x : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    exp (a*x) ≤ a*exp x + (1-a) := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) ha
    (sub_nonneg.mpr ha1) (by ring)
  simpa using h

theorem step {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hθ : 0 < θ) (hw : Valid w) (hb : |b| ≤ r) (hr : r ≤ 1/2) :
    p w b * exp (a*(pot θ (post w b)-pot θ w)) +
    p w (-b) * exp (a*(pot θ (post w (-b))-pot θ w)) ≤ exp (a*(16*r^2*θ)) := by
  have hp := (kernel hw hb hr).1
  have hb' : |-b| ≤ r := by rwa [abs_neg]
  have hp' := (kernel hw hb' hr).1
  have one : p w b + p w (-b) = 1 := by unfold p; ring
  have non := phi_nonneg hθ hw
  have pos : 0 < 1+phi θ w := by positivity
  have bound (x : ℝ) (hx : |x| ≤ r) :
      exp (a*(pot θ (post w x)-pot θ w)) ≤
        a*((1+phi θ (post w x))/(1+phi θ w))+(1-a) := by
    have nn := phi_nonneg hθ (kernel hw hx hr).2.1
    apply (tangent ha ha1).trans
    unfold pot
    rw [Real.exp_sub,Real.exp_log (by positivity),Real.exp_log pos]
  refine (add_le_add (mul_le_mul_of_nonneg_left (bound b hb) hp)
    (mul_le_mul_of_nonneg_left (bound (-b) hb') hp')).trans ?_
  apply le_trans _ (Real.add_one_le_exp _)
  have hh := meanPhi hθ hw hb hr
  have e : (p w b * (1+phi θ (post w b)) + p w (-b) * (1+phi θ (post w (-b)))) /
      (1+phi θ w) ≤ 1 + 16*r^2*θ := by
    rw [div_le_iff₀ pos]
    nlinarith only [hh,one,show 0 ≤ 16*r^2*θ*phi θ w by positivity]
  calc
    _ = a*((p w b * (1+phi θ (post w b)) + p w (-b) * (1+phi θ (post w (-b)))) /
          (1+phi θ w)) + (1-a)*(p w b + p w (-b)) := by ring
    _ ≤ a*(1+16*r^2*θ) + (1-a)*1 :=
      add_le_add (mul_le_mul_of_nonneg_left e ha) (le_of_eq (by rw [one]))
    _ = _ := by ring

#print axioms step
#print axioms drift
#print axioms spread
#print axioms meanPhi
end
end Posterior

