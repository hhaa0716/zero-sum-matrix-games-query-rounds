import FrontBitWitness
import R5Public

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}

open FrontBitBlocks
variable {P : ℕ}
def width (K h P : ℕ) := 2*h*P*K
def rebate (K h P : ℕ) (x : ℚ) := (3/2 + 1/(2*h*P) - x)/K
def flipGame (K h P : ℕ) (A : MatrixInput N) : MatrixInput N :=
  fun i j => rebate K h P (A j i)

theorem rebate_grid (hK : 2 ≤ K) (hh : 0<h) (hP : 0<P)
    (x : ℚ) (hx : x ∈ Set.Icc (0:ℚ) 1)
    (eq : (ones (2*h) x:ℚ) = ((2*h:ℕ):ℚ)*x) :
    (ones (width K h P) (rebate K h P x):ℚ) = (width K h P:ℚ)*rebate K h P x ∧
    ones (width K h P) (rebate K h P x) ≤ width K h P := by
  have k : (2:ℚ)≤ K := by exact_mod_cast hK
  have hh1 : (1:ℚ)≤ h := by exact_mod_cast hh
  have b : (1:ℚ)≤ P := by exact_mod_cast hP
  have kp : (0:ℚ)<K := by linarith
  have small : 1/(2*h*(P:ℚ)) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hh1 b (by norm_num : (0:ℚ)≤1) (by linarith)]
  have nn : 0 ≤ rebate K h P x := by
    unfold rebate
    apply div_nonneg _ kp.le
    linarith [hx.2,show (0:ℚ)≤1/(2*h*P) by positivity]
  have cap : rebate K h P x ≤ 1 := by
    unfold rebate
    rw [div_le_iff₀ kp]
    linarith [hx.1]
  let z : ℤ := 3*h*P+1-(ones (2*h) x:ℤ)*P
  have ident : (width K h P:ℚ)*rebate K h P x = z := by
    unfold width rebate z
    push_cast
    rw [eq]
    push_cast
    field_simp
  have nz : 0 ≤ z := by
    have v : (0:ℚ) ≤ z := ident ▸ mul_nonneg (Nat.cast_nonneg _) nn
    exact_mod_cast v
  obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le nz
  rw [hi,Int.cast_natCast] at ident
  have id : ones (width K h P) (rebate K h P x) = i := by
    unfold ones
    rw [ident,Nat.floor_natCast]
  rw [id]
  refine ⟨ident.symm,?_⟩
  have u : (i:ℚ) ≤ (width K h P:ℚ) := by
    simpa only [mul_one,ident] using mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (width K h P))
  exact_mod_cast u

theorem affine (x : Mix (Fin N)) (A : MatrixInput N) (j : Fin N) :
    mean x (arr (flipGame K h P A) j) =
      (3/2+1/(2*(h:ℝ)*P) - mean x (fun i => arr A i j))/K := by
  simp only [mean,arr,flipGame,rebate,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_mul,←mul_div_assoc,←sum_div,mul_sub,
    sum_sub_distrib,←sum_mul,x.property.2,one_mul]

theorem shifted_up (_hK : 0<K) {A : MatrixInput N} (x : Mix (Fin N))
    (hx : lower (arr A) x (1/2+1/(2*(h:ℝ)*P))) :
    upper (arr (flipGame K h P A)) x (1/(K:ℝ)) := by
  intro j
  rw [affine]
  exact div_le_div_of_nonneg_right (by linarith [hx j]) (by positivity)

theorem shifted_back (hK : 0<K) {A : MatrixInput N} (x : Mix (Fin N))
    (hx : upper (arr (flipGame K h P A)) x (1/(K:ℝ)+s)) :
    lower (arr A) x (1/2+1/(2*(h:ℝ)*P)-K*s) := by
  intro j
  have v := hx j
  rw [affine,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)] at v
  linarith

#print axioms rebate_grid
#print axioms shifted_up
#print axioms shifted_back
end
end PublicRounds

