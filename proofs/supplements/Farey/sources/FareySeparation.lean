import Mathlib

/-! Sharp uniform spacing for the denominator promise of Appendix E. -/

namespace Paper01.FareySeparation

/-- A value in the unit interval presented using an integer numerator and a
    positive denominator at most `D`. Lowest terms are unnecessary. -/
def BoundedFraction (D : ℕ) (x : ℝ) : Prop :=
  ∃ p q : ℕ, 0 < q ∧ q ≤ D ∧ p ≤ q ∧ x = (p : ℝ) / q

private theorem product_bound {q r D : ℕ} (hq : q ≤ D) (hr : r ≤ D)
    (hne : q ≠ r) : q * r ≤ D * (D - 1) := by
  rcases lt_or_gt_of_ne hne with h | h
  · calc q * r ≤ (D - 1) * D := Nat.mul_le_mul (by omega) hr
         _ = _ := Nat.mul_comm _ _
  · exact Nat.mul_le_mul hq (by omega)

private theorem gap_cross {p q c r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (h : (p : ℝ) / q < (c : ℝ) / r) :
    1 / ((q : ℝ) * r) ≤ (c : ℝ) / r - (p : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hcross : p * r < c * q := by
    exact_mod_cast (div_lt_div_iff₀ hqr hrr).mp h
  have hstep : (p : ℝ) * r + 1 ≤ (c : ℝ) * q := by
    exact_mod_cast (show p * r + 1 ≤ c * q by omega)
  apply (div_le_iff₀ (mul_pos hqr hrr)).mpr
  calc (1 : ℝ) ≤ (c : ℝ) * q - (p : ℝ) * r := by linarith
       _ = ((c : ℝ) / r - (p : ℝ) / q) * (q * r) := by
         field_simp

/-- Any two distinct ordered promised values are separated by at least
    `1 / (D * (D-1))`, even when their supplied presentations are unreduced. -/
theorem separation {D : ℕ} (hD : 2 ≤ D) {x y : ℝ}
    (hx : BoundedFraction D x) (hy : BoundedFraction D y) (hxy : x < y) :
    1 / ((D : ℝ) * (D - 1)) ≤ y - x := by
  obtain ⟨p,q,hq,hqD,_,rfl⟩ := hx
  obtain ⟨c,r,hr,hrD,_,rfl⟩ := hy
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases heq : q = r
  · subst r
    have hpc : p < c := by exact_mod_cast (div_lt_div_iff_of_pos_right hqr).mp hxy
    have hstep : (p : ℝ) + 1 ≤ c := by exact_mod_cast (show p + 1 ≤ c by omega)
    have hqDr : (q : ℝ) ≤ D := by exact_mod_cast hqD
    calc 1 / ((D : ℝ) * (D - 1)) ≤ 1 / q := by
           apply one_div_le_one_div_of_le hqr
           exact hqDr.trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ (D : ℝ)) (by linarith : 0 ≤ (D : ℝ) - 2)])
         _ ≤ (c : ℝ) / q - (p : ℝ) / q := by
           rw [← sub_div]
           exact div_le_div_of_nonneg_right (by linarith) hqr.le
  · have hrr : (0 : ℝ) < r := by exact_mod_cast hr
    have hprod : (q : ℝ) * r ≤ (D : ℝ) * ((D - 1 : ℕ) : ℝ) := by
      exact_mod_cast product_bound hqD hrD heq
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one] at hprod
    exact (one_div_le_one_div_of_le (mul_pos hqr hrr) hprod).trans (gap_cross hq hr hxy)

/-- The consecutive pair 1/D and 1/(D−1) achieves the lower bound. -/
theorem sharp_pair {D : ℕ} (hD : 2 ≤ D) :
    BoundedFraction D (1 / (D : ℝ)) ∧
    BoundedFraction D (1 / ((D : ℝ) - 1)) ∧
    1 / (D : ℝ) < 1 / ((D : ℝ) - 1) ∧
    1 / ((D : ℝ) - 1) - 1 / (D : ℝ) = 1 / ((D : ℝ) * (D - 1)) := by
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  refine ⟨⟨1,D,by omega,le_rfl,by omega,by norm_num⟩,
    ⟨1,D-1,by omega,by omega,by omega,?_⟩,
    one_div_lt_one_div_of_lt hpos (by linarith), ?_⟩
  · norm_num [Nat.cast_sub (by omega : 1 ≤ D)]
  · field_simp
    ring

/-- The minimum of the positive differences is exactly the advertised gap.
    Both membership and the universal lower bound use the same value promise. -/
theorem least_positive_difference {D : ℕ} (hD : 2 ≤ D) :
    IsLeast {g : ℝ | ∃ x y : ℝ, BoundedFraction D x ∧ BoundedFraction D y ∧
      x < y ∧ g = y - x} (1 / ((D : ℝ) * (D - 1))) := by
  obtain ⟨hx,hy,hxy,hg⟩ := sharp_pair hD
  refine ⟨⟨_,_,hx,hy,hxy,hg.symm⟩,?_⟩
  rintro g ⟨x,y,hx',hy',hxy',rfl⟩
  exact separation hD hx' hy' hxy'

#print axioms separation
#print axioms sharp_pair
#print axioms least_positive_difference
end Paper01.FareySeparation
