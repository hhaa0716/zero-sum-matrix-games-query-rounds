import GapEndLowerParam

namespace Paper01.GapEndLowerParam

/-- Remove the stopping ceiling and convert the collision lower bound
to the ambient dimension. The budget is for one input, maximized over
the promised family by the calling theorem. -/
theorem normalize {N : ℕ} {x q : ℝ} (s : Scale N x) (hx : 4 ≤ x) (hq : 0 ≤ q)
    (test : (7/12:ℝ) ≤ 1/2+(⌈12*q⌉₊:ℝ)*collision s.m s.r) :
    (N:ℝ)*x^8/6912 ≤ q := by
  let z := s.m^s.r
  have twice : 2*s.r ≤ z := s.twice
  have rp : 0 < (s.r:ℝ) := by exact_mod_cast s.rpos
  have rm : 0 < s.r := s.rpos
  have base : 0 < (s.m:ℝ) := by exact_mod_cast (show 0 < s.m by have h:=s.radix; omega)
  have dif : 0 < ((z-s.r:ℕ):ℝ) := by exact_mod_cast (show 0 < z-s.r by omega)
  have sub : ((z-s.r:ℕ):ℝ) = (z:ℝ)-s.r := Nat.cast_sub (by omega)
  have hrz : (s.r:ℝ) ≤ ((z-s.r:ℕ):ℝ) := by
    exact_mod_cast (show s.r ≤ z-s.r by omega)
  have m24 : 24 ≤ (s.m:ℝ) := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hx 9
    norm_num at e
    linarith only [e,s.large]
  have a : 1/12 ≤ (⌈12*q⌉₊:ℝ)*s.r/(((z-s.r:ℕ):ℝ)*s.m) := by
    change (7/12:ℝ) ≤ 1/2+(⌈12*q⌉₊:ℝ)*((s.r:ℝ)/((z-s.r:ℕ):ℝ)/s.m) at test
    rw [div_div,←mul_div_assoc] at test
    linarith only [test]
  have b := (le_div_iff₀ (mul_pos dif base)).1 a
  have cap := Nat.ceil_lt_add_one (show 0 ≤ 12*q by positivity)
  have c := mul_le_mul_of_nonneg_right cap.le rp.le
  have d := mul_le_mul hrz m24 (by norm_num) dif.le
  have large : ((z-s.r:ℕ):ℝ)*s.m ≤ 288*q*s.r := by nlinarith only [b,c,d]
  have half : (z:ℝ) ≤ 2*((z-s.r:ℕ):ℝ) := by linarith only [sub,hrz]
  have stage : (z:ℝ)*s.m ≤ 576*q*s.r := by
    nlinarith only [large,mul_le_mul_of_nonneg_right half base.le]
  have exp : (N:ℝ) ≤ 6*(z:ℝ) := by simpa [z] using s.expand
  have x0 : 0 < x := by linarith
  have gain : (N:ℝ)*x^9 ≤ (6*(z:ℝ)) * (2*(s.m:ℝ)) := by
    apply mul_le_mul exp (by linarith only [s.large]) (by positivity) (by positivity)
  have qr := mul_le_mul_of_nonneg_left s.rsmall hq
  have final : ((N:ℝ)*x^8)*x ≤ (6912*q)*x := by
    calc
      _ = (N:ℝ)*x^9 := by ring
      _ ≤ (6*(z:ℝ))*(2*(s.m:ℝ)) := gain
      _ = 12*((z:ℝ)*s.m) := by ring
      _ ≤ 12*(576*q*s.r) := by linarith only [stage]
      _ = 6912*(q*s.r) := by ring
      _ ≤ 6912*(q*x) := by linarith only [qr]
      _ = _ := by ring
  linarith only [(le_of_mul_le_mul_right final x0)]

#print axioms normalize
end Paper01.GapEndLowerParam
