import R5Block

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem vol_bounds (hh : 0<h) :
    1 ≤ volume h L ∧ (L:ℝ) ≤ volume h L := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have v := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) L)
  have w := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (h:ℝ)*L+1 by positivity)
  unfold volume
  constructor <;> linarith

theorem floor_keeps {y : ℝ} (hy : 1≤y) (hyL : 2*(L:ℝ) ≤ y) :
    y^L ≤ 2*(⌊y⌋₊:ℝ)^L := by
  have yp : 0<y := by linarith
  have e : 1/y ≤ 1 := (div_le_iff₀ yp).mpr (by linarith)
  have b : 1/2 ≤ 1 + (L:ℝ)*(-(1/y)) := by
    have r : (L:ℝ)/y ≤ 1/2 := (div_le_iff₀ yp).mpr (by linarith)
    rw [mul_neg,mul_one_div]
    linarith
  have c := b.trans (one_add_mul_le_pow (by linarith : -2 ≤ -(1/y)) L)
  have u := mul_le_mul_of_nonneg_right c (show 0≤ y^L by positivity)
  rw [←mul_pow,add_mul,neg_mul,div_mul_cancel₀ _ yp.ne',one_mul] at u
  have a := pow_le_pow_left₀ (show 0≤y+ -1 by linarith)
    (show y+ -1 ≤ (⌊y⌋₊:ℝ) by linarith [Nat.lt_floor_add_one y]) L
  linarith

def root (n h L : ℕ) := ((n:ℝ)/volume h L) ^ ((L:ℝ)⁻¹)

theorem blocked [NeZero n] (hh : 0<h) (hL : 0<L)
    (hs : 2*s*volume h L ≤ 1) (hq : 1≤q)
    (scale : 1200*volume h L*q ≤ root n h L)
    (alg : FirstReadAlgorithm (n:=n) μ D task s R (n*q)) : h*L < R := by
  let y := root n h L
  change _ ≤ y at scale
  obtain ⟨v1,vL⟩ := vol_bounds (L:=L) hh
  have vp : 0 < volume h L := by linarith
  have pq := mul_le_mul_of_nonneg_left hq vp.le
  have hy : 2 ≤ y := by linarith
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have eq : volume h L*y^L = n := by
    unfold y root
    rw [rpow_inv_natCast_pow (by positivity) hL.ne',mul_div_cancel₀ _ vp.ne']
  have m2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have mev := Nat.lt_floor_add_one y
  have long : 600*volume h L*q ≤ (⌊y⌋₊:ℝ) := by linarith
  apply bit_block hh hL hs m2 (by linarith) _ _ alg
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (by linarith : 0≤y)) L) vp.le).trans_eq eq
  · have sharp := floor_keeps (by linarith : 1 ≤ y) (by linarith : 2*(L:ℝ) ≤ y)
    have hi := mul_le_mul_of_nonneg_left sharp vp.le
    have a := mul_le_mul_of_nonneg_right hi (by linarith : 0≤q)
    rw [eq] at a
    have b := mul_le_mul_of_nonneg_left long (show 0 ≤ (⌊y⌋₊:ℝ)^L by positivity)
    linarith only [a,b,mul_pos hp (by linarith : 0<q)]

#print axioms floor_keeps
#print axioms blocked
end
end RoundBudget

