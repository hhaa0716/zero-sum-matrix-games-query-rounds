import TightFamilyLargeRun
import TightPrefixCost

/-! Finite, uniform cost of exact discrimination in the large-alphabet case.
In particular it applies to the alphabet used for the diagonal lower bound. -/
namespace Paper01.TightLargeBinaryCost
open FrontEncoding TightFamilyLargeRun Adaptive
noncomputable section
variable {h l m N : ℕ} [NeZero (2*h)] [NeZero (dimension h l m*(2*h))]

theorem exact {x : ℝ} (hx : x = Real.log (N : ℝ)) (hp : 0 < x) (hy : 1 ≤ Real.log x)
    (hh : 0 < h) (hm : 2 ≤ m) (fit : dimension h l m*(2*h) ≤ N)
    (radix : x^2 < (m:ℝ)) (gap : 2*(h:ℝ)*((h:ℝ)*(l+1)+1) < x)
    (b : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) :
    let tr := run (queryRule fit) (fun _ p => host fit b xr dig p.1 p.2) (rounds h l)
    output fit tr = b ∧ (rounds h l : ℝ) ≤ 5*x/Real.sqrt (Real.log x) ∧
      (queryCount tr : ℝ) ≤ 3 * N * x := by
  have fit' : 2*h*(h*(l+1)+1)*m^(l+1) ≤ N := by
    simpa only [dimension,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using fit
  have gap' : 2*(h:ℝ)*((h:ℝ)*((l+1:ℕ):ℝ)+1) < x := by simpa using gap
  have rr : rounds h l = 2*(h*(l+1)+1)+1 := by
    unfold rounds FrontPay.count
    ring
  obtain ⟨tim,lines⟩ := TightPrefixCost.large_certificate hx hp hy hh (Nat.succ_pos l)
    hm fit' radix gap'
  rw [←rr] at tim lines
  obtain ⟨ans,paid⟩ := TightFamilyLargeRun.correct hh fit b xr dig
  refine ⟨ans,tim,?_⟩
  have pp : (((queryCount (run (queryRule fit) (fun _ p => host fit b xr dig p.1 p.2)
       (rounds h l))):ℕ):ℝ) ≤ ((rounds h l*N*(h+1) : ℕ):ℝ) := by exact_mod_cast paid
  have mul := mul_le_mul_of_nonneg_left lines (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  push_cast at pp mul
  nlinarith only [pp,mul]

theorem prescribed_radix {x : ℝ} (hx : 4 ≤ x) (radix : x^9/2 ≤ (m:ℝ)) :
    x^2 < (m:ℝ) := by
  have strict : 2 < x^7 := by
    have z : (4:ℝ)^7 ≤ x^7 := by gcongr
    linarith
  have high := mul_lt_mul_of_pos_left strict (by positivity : 0<x^2)
  nlinarith only [radix,high]

theorem concrete_diagonal {x : ℝ} (hx : x = Real.log (N:ℝ)) (hx4 : 4 ≤ x)
    (hy : 1 ≤ Real.log x) (hh : 0 < h) (hm : 2 ≤ m) (fit : dimension h l m*(2*h) ≤ N)
    (radix : x^9/2 ≤ (m:ℝ)) (gap : 2*(h:ℝ)*((h:ℝ)*(l+1)+1) < x) :
    ∀ (b : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m),
      let tr := run (queryRule fit) (fun _ p => host fit b xr dig p.1 p.2) (rounds h l)
      output fit tr = b ∧ (rounds h l:ℝ) ≤ 5*x/Real.sqrt (Real.log x) ∧
        (queryCount tr:ℝ) ≤ 3*N*x :=
  fun b xr dig => TightLargeBinaryCost.exact hx (by linarith) hy hh hm fit (prescribed_radix hx4 radix)
    gap b xr dig

#print axioms exact
#print axioms prescribed_radix
#print axioms concrete_diagonal
end
end Paper01.TightLargeBinaryCost
