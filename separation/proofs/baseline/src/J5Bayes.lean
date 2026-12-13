import AdaptiveMoment
import V2Hybrid
import Mixture

namespace Matched.Center
open Real Posterior
noncomputable section
def F (θ : ℝ) := -θ/(1-θ)
def coef (θ w : ℝ) := w + (1-w)*F θ
def prob (θ w b : ℝ) := (1+coef θ w*b)/2
def nextW (θ w b : ℝ) := w*(1+b)/(1+coef θ w*b)
variable {θ w b r : ℝ}

theorem F_bound (hθ : 0 < θ) (h1 : θ ≤ 1/4) : -1/3 ≤ F θ ∧ F θ ≤ 0 := by
  have h : 0 < 1-θ := by linarith
  unfold F
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

theorem centered (h1 : θ ≤ 1/4) : coef θ θ = 0 := by
  have h : 0 < 1-θ := by linarith
  unfold coef F
  field_simp
  ring

theorem coef_bound (hθ : 0 < θ) (h1 : θ ≤ 1/4) (hw : Valid w) :
    |coef θ w| ≤ 1 ∧ coef θ w ≤ w ∧ w - coef θ w ≤ 4/3 := by
  obtain ⟨a,d⟩ := F_bound hθ h1
  obtain ⟨hw0,hw1⟩ := hw
  have lo := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hw1)
  have hi := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw1) d
  unfold coef
  rw [abs_le]; constructor <;> constructor <;> linarith

theorem kernel (hθ : 0 < θ) (h1 : θ ≤ 1/4)
    (hw : Valid w) (hb : |b| ≤ r) (hr : r ≤ 1/8) :
    0 ≤ prob θ w b ∧ Valid (nextW θ w b) ∧ |nextW θ w b-w| ≤ 2*r*w ∧
    prob θ w b * nextW θ w b = w*(1+b)/2 := by
  obtain ⟨hk,hlo,hhi⟩ := coef_bound hθ h1 hw
  obtain ⟨hw0,hw1⟩ := hw
  have hb0 := (abs_le.mp hb).1
  have hr0 := (abs_nonneg b).trans hb
  have hd : 7/8 ≤ 1+coef θ w*b := by
    have ha : |coef θ w*b| ≤ 1*r := by rw [abs_mul];gcongr
    linarith [(abs_le.mp ha).1]
  have hd' : 0 < 1+coef θ w*b := by linarith
  have eq : nextW θ w b - w = w*(1-coef θ w)*b/(1+coef θ w*b) := by
    unfold nextW
    rw [div_sub' hd'.ne']
    congr 1
    ring
  refine ⟨by unfold prob; positivity, ⟨?_,?_⟩,?_,?_⟩
  · exact div_nonneg (mul_nonneg hw0 (by linarith)) hd'.le
  · unfold nextW
    apply (div_le_iff₀ hd').mpr
    have f := F_bound hθ h1
    have pos : 0 ≤ 1+F θ*b := by nlinarith [(abs_le.mp hb).2,f.1,f.2]
    unfold coef
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1) pos]
  · rw [eq,abs_div,abs_mul,abs_of_nonneg (mul_nonneg hw0
      (show 0 ≤ 1-coef θ w by linarith)),abs_of_pos hd']
    apply (div_le_iff₀ hd').mpr
    have f := F_bound hθ h1
    have ok : 1-coef θ w ≤ 7/4 := by unfold coef;nlinarith [f.1,f.2]
    calc
      _ ≤ w*(7/4)*r := by gcongr
      _ = 2*r*w*(7/8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  · unfold nextW prob
    field_simp
theorem meanPhi (hθ : 0 < θ) (h1 : θ ≤ 1/4) (hw : Valid w) (hb : |b| ≤ r) (hr : r ≤ 1/8) :
    prob θ w b * phi θ (nextW θ w b) + prob θ w (-b) * phi θ (nextW θ w (-b)) ≤
      phi θ w + 16*r^2*θ := by
  obtain ⟨hp,hv,hj,e⟩ := kernel hθ h1 hw hb hr
  obtain ⟨hp',hv',hj',e'⟩ := kernel hθ h1 hw (b:=-b) (by rwa [abs_neg]) hr
  have hd := mul_le_mul_of_nonneg_left (drift hθ hw hv hj).2 hp
  have hd' := mul_le_mul_of_nonneg_left (drift hθ hw hv' hj').2 hp'
  have one : prob θ w b + prob θ w (-b) = 1 := by unfold prob; ring
  linear_combination hd + hd' + slope θ w * e + slope θ w * e' +
    (phi θ w + 16*r^2*θ - slope θ w * w) * one

theorem step {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hθ : 0 < θ) (h1 : θ ≤ 1/4) (hw : Valid w) (hb : |b| ≤ r) (hr : r ≤ 1/8) :
    prob θ w b * exp (a*(pot θ (nextW θ w b)-pot θ w)) +
    prob θ w (-b) * exp (a*(pot θ (nextW θ w (-b))-pot θ w)) ≤ exp (a*(16*r^2*θ)) := by
  have hp := (kernel hθ h1 hw hb hr).1
  have hb' : |-b| ≤ r := by rwa [abs_neg]
  have hp' := (kernel hθ h1 hw hb' hr).1
  have one : prob θ w b + prob θ w (-b) = 1 := by unfold prob; ring
  have non := phi_nonneg hθ hw
  have pos : 0 < 1+phi θ w := by positivity
  have bound (x : ℝ) (hx : |x| ≤ r) :
      exp (a*(pot θ (nextW θ w x)-pot θ w)) ≤
        a*((1+phi θ (nextW θ w x))/(1+phi θ w))+(1-a) := by
    have nn := phi_nonneg hθ (kernel hθ h1 hw hx hr).2.1
    apply (tangent ha ha1).trans
    unfold pot
    rw [Real.exp_sub,Real.exp_log (by positivity),Real.exp_log pos]
  refine (add_le_add (mul_le_mul_of_nonneg_left (bound b hb) hp)
    (mul_le_mul_of_nonneg_left (bound (-b) hb') hp')).trans ?_
  apply le_trans _ (Real.add_one_le_exp _)
  have hh := meanPhi hθ h1 hw hb hr
  have e : (prob θ w b * (1+phi θ (nextW θ w b)) + prob θ w (-b) * (1+phi θ (nextW θ w (-b)))) /
      (1+phi θ w) ≤ 1 + 16*r^2*θ := by
    rw [div_le_iff₀ pos]
    nlinarith only [hh,one,show 0 ≤ 16*r^2*θ*phi θ w by positivity]
  calc
    _ = a*((prob θ w b * (1+phi θ (nextW θ w b)) + prob θ w (-b) * (1+phi θ (nextW θ w (-b)))) /
          (1+phi θ w)) + (1-a)*(prob θ w b + prob θ w (-b)) := by ring
    _ ≤ a*(1+16*r^2*θ) + (1-a)*1 :=
      add_le_add (mul_le_mul_of_nonneg_left e ha) (le_of_eq (by rw [one]))
    _ = _ := by ring

#print axioms step
end
end Matched.Center