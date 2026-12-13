import Edge2Column

/-! Smooth likelihood truncation. For W the reverse likelihood and λ>0,
use W/(1+2λW). Each signed row constraint now has an exponential tail
that depends only on E[W²], even though W itself can be very large. -/
namespace Edge2
open Finset
open Real (exp)
noncomputable section

theorem smoothExp {x g : ℝ} (hx : 0 ≤ x) (hg : |g| ≤ 1) :
    exp (x*g/(1+2*x)) ≤ 1+x*g+4*x^2 := by
  let z := x*g/(1+2*x)
  let D := 1+(2-g)*x
  obtain ⟨lo,hi⟩ := abs_le.mp hg
  have hd : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) hx)
  have eq : 1-z = D/(1+2*x) := by unfold z D; field_simp;ring
  have he : 1-z ≤ (exp z)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-z)]
  rw [eq,← one_div,div_le_div_iff₀ (by positivity) (Real.exp_pos z),one_mul] at he
  apply le_trans ((le_div_iff₀ hd).mpr (by rw [mul_comm]; exact he) :
    exp z ≤ (1+2*x)/D)
  rw [div_le_iff₀ hd]
  have h1 : 0 ≤ 4+2*g-g^2 := by nlinarith
  have h2 : 0 ≤ 2-g := by linarith
  unfold D
  nlinarith only [mul_nonneg h1 (sq_nonneg x),
    mul_nonneg h2 (show 0 ≤ x^3 by positivity)]

variable {n m k : ℕ} {s a : ℝ} {H : Row m}
def scale (s : ℝ) (k : ℕ) := s/(8*drift s ^ k)
def smoothed (s : ℝ) (k : ℕ) (H x : Row m) :=
  weight s H x / (1+2*scale s k*weight s H x)
def tiltExp (s a : ℝ) (k : ℕ) (H : Row m) (i : Fin m) (x : Row m) :=
  exp (scale s k * (smoothed s k H x * residual s a i x))

theorem scalePos (hs : 0 < s) (k : ℕ) : 0 < scale s k := by
  unfold scale drift;positivity
theorem smoothedPos (hs : 0 < s) (hs' : s ≤ 1/32) (k : ℕ) (H x : Row m) :
    0 < smoothed s k H x := by
  have hw := weightPos hs hs' H x
  have hl := scalePos hs k
  unfold smoothed;positivity

theorem mgf (hs : 0 < s) (hs' : s ≤ 1/32) (hk : (hits H).card ≤ k)
    (ha : a = 1 ∨ a = -1) (i : Fin m) :
    E (colP s H) (tiltExp s a k H i) ≤ exp (-(scale s k)*s/2) := by
  let L := scale s k
  let W := weight s H
  let g := residual s a i
  have hl : 0 < L := scalePos hs _
  have pt (x : Row m) : tiltExp s a k H i x ≤
      1 + L*(W x * g x) + 4*L^2*(W x ^ 2) := by
    have hw : 0 < W x := weightPos hs hs' _ _
    have hg : |g x| ≤ 1 := by
      unfold g residual
      rcases ha with rfl|rfl <;> cases x i <;> simp only [bit,if_true,Bool.false_eq_true,
        if_false] <;> rw [abs_le] <;> constructor <;> linarith
    have e := smoothExp (mul_pos hl hw).le hg
    change exp (L * (W x / (1+2*L*W x) * g x)) ≤ _
    convert e using 1 <;> first | rfl | ring1 | (congr 1;ring1)
  have hp := colDist hs hs' H
  have e := hp.mono pt
  rw [E_add,E_add,hp.const,E_scale,E_scale] at e
  have av : E (colP s H) (fun x => W x*g x) = -s := weightedResidual hs hs' H a i
  rw [av] at e
  have h2 : E (colP s H) (fun x => W x ^ 2) ≤ drift s ^ k := weightMoment hs hs' hk
  have ee : L*(drift s ^ k)=s/8 := by
    unfold L scale
    have hd : 0 < drift s := by unfold drift; positivity
    field_simp
  apply le_trans _ (Real.add_one_le_exp _)
  change _ ≤ -L*s/2+1
  nlinarith only [e,mul_le_mul_of_nonneg_left h2 (sq_nonneg L),
    congrArg (fun t => t*L) ee]

#print axioms smoothExp
#print axioms mgf
end
end Edge2
