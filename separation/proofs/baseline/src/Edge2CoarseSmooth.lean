import Edge2CoarseColumn
namespace Edge2.Coarse
open Finset
open Real (exp)
noncomputable section
variable {m k : ℕ} {s : Rates} {H : Row m}
def scale (s : Rates) (k : ℕ)  := s.e/(8*drift s ^ k)
def smoothed (s : Rates) (k : ℕ) (H x : Row m) :=
  weight s H x / (1+2*scale s k*weight s H x)
def tiltExp (s : Rates) (k : ℕ) (H : Row m) (i : Fin m) (x : Row m) :=
  exp (scale s k * (smoothed s k H x * residual s i x))

theorem scalePos (hs : OK s) (k : ℕ) : 0 < scale s k := by
  unfold scale
  have d : 0 < drift s := zero_lt_one.trans_le (driftOne hs)
  have e := hs.he
  positivity
theorem smoothedPos (hs : OK s) (k : ℕ) (H x : Row m) :
    0 < smoothed s k H x := by
  have hw := weightPos hs H x
  have hl := scalePos hs k
  unfold smoothed;positivity

theorem mgf (hs : OK s) (hk : (hits H).card ≤ k)
    (i : Fin m) :
    E (colP s H) (tiltExp s k H i) ≤ exp (-(scale s k)*s.e/2) := by
  let L := scale s k
  let W := weight s H
  let g := residual s i
  have hl : 0 < L := scalePos hs _
  have pt (x : Row m) : tiltExp s k H i x ≤
      1 + L*(W x * g x) + 4*L^2*(W x ^ 2) := by
    have hw : 0 < W x := weightPos hs _ _
    have hg : |g x| ≤ 1 := by
      have lo := hs.hp.1
      have hi := hs.hq.2
      have sa := hs.small
      unfold threshold at sa
      have a := hs.he
      have b := hs.hs
      have hl : 0 ≤ bit (x i) := by cases x i <;> simp [bit]
      have hu : bit (x i) ≤ 1 := by cases x i <;> simp [bit]
      unfold g residual
      rw [abs_le]
      constructor <;> linarith
    have e := smoothExp (mul_pos hl hw).le hg
    change exp (L * (W x / (1+2*L*W x) * g x)) ≤ _
    convert e using 1 <;> first | rfl | ring1 | (congr 1;ring1)
  have hp := colDist hs H
  have e := hp.mono pt
  rw [E_add,E_add,hp.const,E_scale,E_scale] at e
  have av : E (colP s H) (fun x => W x*g x) = -s.e := weightedResidual hs H i
  rw [av] at e
  have h2 : E (colP s H) (fun x => W x ^ 2) ≤ drift s ^ k := weightMoment hs hk
  have ee : L*(drift s ^ k)=s.e/8 := by
    unfold L scale
    have hd : 0 < drift s := zero_lt_one.trans_le (driftOne hs)
    field_simp
  apply le_trans _ (Real.add_one_le_exp _)
  change _ ≤ -L*s.e/2+1
  nlinarith only [e,mul_le_mul_of_nonneg_left h2 (sq_nonneg L),
    congrArg (fun t => t*L) ee]

#print axioms mgf
end
end Edge2.Coarse
