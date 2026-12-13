import R5Numerics
import M5Numbers

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k l D : ℕ} {s e q g B H f y : ℝ}

/-- An eighth root leaves slack for the square of the review period.
The output cap is charged at the actual price 1/(nq). -/
structure Settings (n T : ℕ) (B H q y : ℝ) : Prop extends Data n T B H 1 where
  y1 : 1≤y
  yT : (T:ℝ) ≤ y^4
  budget : q = B^2*y^8
  literal : q ≤ n

def period (n T : ℕ) (y : ℝ) := 1+min (RoundBudget.star y) (RoundBudget.star (W n T))
def rapid (n T : ℕ) (B y : ℝ) := min (B*height n T) (B*y^2)
def reviews (n T : ℕ) (B : ℝ) := RoundBudget.star (B*height n T)+2
def brief (n T : ℕ) (B y : ℝ) := reviews n T B - RoundBudget.star (rapid n T B y)

theorem star_bound {x : ℝ} (hx : 0≤x) : (RoundBudget.star x:ℝ) ≤ x := by
  have h : RoundBudget.star x ≤ ⌊x⌋₊ := star_le.mpr
    ((Nat.lt_floor_add_one _).le.trans (tower_bound _))
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)

namespace Settings
variable (p : Settings n T B H q y)
include p
theorem yp : 0<y := by linarith [p.y1]
theorem np' : 0<(n:ℝ) := by linarith [p.nr]
theorem qp : 0<q := by rw [p.budget]; have := p.bp; have := p.yp; positivity
theorem wp : 1≤W n T := by linarith [p.wl,p.bn]
theorem tw : (T:ℝ) ≤ W n T :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [p.lp] : 1 ≤ log n)).trans p.wlow

def custom (p : Settings n T B H q y) : Tuning T :=
  { p.tune with
    c := 1/((n:ℝ)*q)
    cp := by have := p.np';have := p.qp;positivity }

theorem exact_cap : 1 ≤ p.custom.c*(n*q) :=
  (div_mul_cancel₀ 1 (mul_pos p.np' p.qp).ne').symm.le

theorem less : p.custom.c ≤ p.tune.c := by
  change 1/((n:ℝ)*q) ≤ 1/bill n T B 1
  apply one_div_le_one_div_of_le (by unfold bill;have := p.bp;have := p.tp;have := p.np';positivity)
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) p.yT 2
  rw [←pow_mul,show (4:ℕ)*2=8 from rfl] at v
  unfold bill
  rw [p.budget]
  linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0≤(n:ℝ)*B^2)]

theorem growth : p.custom.b ≤ rapid n T B y ∧ rapid n T B y ≤ p.custom.L := by
  have h : p.custom.b=B := by simp [custom,Data.tune]
  rw [h]
  exact ⟨le_min (le_mul_of_one_le_right p.bp.le p.gu)
    (le_mul_of_one_le_right p.bp.le (one_le_pow₀ p.y1)),min_le_left ..⟩

theorem rare : 12*shrink p.custom.b ≤ p.custom.d := by
  have z : 2*B ≤ exp (2*B) := by linarith [add_one_le_exp (2*B)]
  simp only [custom,Data.tune,mul_one,shrink,neg_mul,exp_neg]
  have b := p.bp
  rw [←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) b]
  linarith

theorem period_y : (period n T y:ℝ) ≤ 2*y := by
  unfold period
  rw [Nat.cast_add,Nat.cast_one]
  have a := Nat.cast_le (α:=ℝ) |>.mpr (min_le_left (RoundBudget.star y) (RoundBudget.star (W n T)))
  linarith [star_bound p.yp.le,p.y1]

theorem period_w : (period n T y:ℝ) ≤ 2*W n T := by
  unfold period
  rw [Nat.cast_add,Nat.cast_one]
  have a := Nat.cast_le (α:=ℝ) |>.mpr (min_le_right (RoundBudget.star y) (RoundBudget.star (W n T)))
  linarith [star_bound (by linarith [p.wp] : 0≤W n T),p.wp]

theorem counters :
    RoundBudget.star p.custom.L+1 < RoundBudget.star p.custom.b+reviews n T B ∧
    RoundBudget.star p.custom.L+1 < RoundBudget.star (rapid n T B y)+brief n T B y := by
  simp only [custom,Data.tune,brief,reviews]
  omega
#print axioms exact_cap
#print axioms less
#print axioms growth
#print axioms counters
end Settings
end
end Review.Fine

