import Batch2Samples
import Mathlib.Data.Nat.Choose.Bounds

namespace Batch2
open Finset Real
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]
variable {j r : ℕ} {h H L n T : ℝ}

def draws (j : ℕ) (h : ℝ) := ⌈8*(j+1:ℝ)/h^2⌉₊
def levels (h : ℝ) := ⌊8/h⌋₊+1
abbrev Family (I : Type) (j : ℕ) (h : ℝ) := Sym I (draws j h) × Fin (levels h)

theorem draw_bounds (j : ℕ) (hh : 0 < h) (hh1 : h ≤ 1) :
    0 < draws j h ∧ 8*(j+1:ℝ) ≤ draws j h*h^2 ∧ (draws j h:ℝ) ≤ 9*(j+1:ℝ)/h^2 := by
  have h2 : 0 < h^2 := by positivity
  have hj : 0 ≤ (j:ℝ) := by positivity
  refine ⟨Nat.ceil_pos.mpr (by positivity),(div_le_iff₀ h2).mp (Nat.le_ceil _),?_⟩
  apply (Nat.ceil_lt_add_one (show 0 ≤ 8*(j+1:ℝ)/h^2 by positivity)).le.trans
  field_simp
  nlinarith

theorem level_approx (hh : 0 < h) {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    ∃ k : Fin (levels h), w - h/8 ≤ (k.val:ℝ)*h/8 ∧ (k.val:ℝ)*h/8 ≤ w := by
  let k := ⌊8*w/h⌋₊
  have hk : k ≤ ⌊8/h⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right
    (by linarith [hw.2] : (8:ℝ)*w ≤ 8) hh.le)
  refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,?_⟩
  change w - h/8 ≤ (k:ℝ)*h/8 ∧ (k:ℝ)*h/8 ≤ w
  have hw0 := hw.1
  have lo : (k:ℝ)*h ≤ 8*w := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  have hi : 8*w < ((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  constructor <;> linarith

theorem level_count (hh : 0 < h) (hh1 : h ≤ 1) :
    log (levels h) ≤ 3/h^2 := by
  have hi : (levels h:ℝ) ≤ 9/h := by
    unfold levels
    push_cast
    have a := Nat.floor_le (show 0 ≤ 8/h by positivity)
    apply (add_le_add_left a 1).trans
    field_simp;linarith
  have l9 : log 9 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (3:ℝ)=1+1+1 by norm_num,
      Real.exp_add,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9,show (2:ℝ) < exp 1 from Real.exp_one_gt_two,
      mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by linarith [Real.exp_one_gt_two])
        (sq_nonneg (exp 1))]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv,← one_div] at hl
  apply (Real.log_le_log (show (0:ℝ) < levels h by unfold levels; positivity) hi).trans
  rw [Real.log_div (by norm_num) hh.ne']
  calc
    _ ≤ 2+1/h := by linarith
    _ ≤ 3/h^2 := by field_simp;nlinarith

theorem choose_bound (n r : ℕ) (hr : 0 < r) :
    ((n+r-1).choose r:ℝ) ≤
      exp ((r:ℝ)*(1 + log (1 + (n:ℝ)/r))) := by
  have hr0 : 0 < (r:ℝ) := by positivity
  have hbase : 0 < 1+(n:ℝ)/r := by positivity
  have h1 : ((n+r-1:ℕ):ℝ) ≤ (1+(n:ℝ)/r)*r := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ hr0.ne']
    exact_mod_cast (show n+r-1 ≤ r+n by omega)
  have hc := Nat.choose_le_pow_div (α:=ℝ) r (n+r-1)
  apply hc.trans
  calc
    _ ≤ ((1+(n:ℝ)/r)*r)^r / (r.factorial:ℝ) := by gcongr
    _ = ((r:ℝ)^r / (r.factorial:ℝ))*(1+(n:ℝ)/r)^r := by rw [mul_pow];ring
    _ ≤ exp (r:ℝ) * (1+(n:ℝ)/r)^r :=
        mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp r hr0.le r) (by positivity)
    _ = _ := by rw [mul_add,mul_one,Real.exp_add,Real.exp_nat_mul,Real.exp_log hbase]

theorem scale_log (n T L H h : ℝ) (j : ℕ)
    (ht : 0 < T) (hnt : T ≤ n) (hL : L = 1 + log (n/T)) (hl : 1 ≤ L)
    (hH : T*H^2 = L) (hh : h=2^j*H) (hr : 0 < r) (rd : 8*(j+1:ℝ) ≤ r*h^2) :
    1 + log (1+n/r) ≤ 4*(j+1:ℝ)*L := by
  have hr0 : 0 < (r:ℝ) := by positivity
  have hn := ht.trans_le hnt
  have hq : 1 ≤ n/T := (one_le_div ht).mpr hnt
  have hl0 : 0 < L := by linarith
  have h4 : 1 ≤ (4:ℝ)^j := one_le_pow₀ (by norm_num)
  have id : n*h^2 = n/T*L*4^j := by
    calc
      _ = n * ((2^j)^2 * H^2) := by rw [hh,mul_pow]
      _ = _ := by
        rw [← pow_mul,mul_comm j 2,pow_mul,show (2:ℝ)^2=4 by norm_num,← hH]
        field_simp
  have low : 1 ≤ n*h^2 := by
    rw [id]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq hl) h4
  have high : n/r ≤ n*h^2 := by
    rw [div_le_iff₀ hr0]
    have e : 1 ≤ r*h^2 := by linarith [show 0 ≤ (j:ℝ) by positivity]
    nlinarith only [mul_le_mul_of_nonneg_left e hn.le]
  have hsum : 1+n/r ≤ 2*(n/T)*L*4^j := by linarith
  have hlog := Real.log_le_log (show 0 < 1+n/r by positivity) hsum
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hl0.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hlog
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h4' : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; linarith
  have hj : 0 ≤ (j:ℝ) := by positivity
  nlinarith [Real.log_le_sub_one_of_pos hl0]

theorem family_count (I : Type) [Fintype I] [Nonempty I]
    (T L H h : ℝ) (j : ℕ)
    (ht : 0 < T) (hnt : T ≤ Fintype.card I) (hL : L = 1 + log (Fintype.card I/T))
    (hl : 1 ≤ L) (hH : T*H^2 = L) (hh : h=2^j*H) (pos : 0 < h) (hh1 : h ≤ 1) :
    log (Fintype.card (Family I j h)) ≤ 40 * (j+1:ℝ)^2 * L / h^2 := by
  obtain ⟨hr,rd,ru⟩ := draw_bounds j pos hh1
  have hi := scale_log (Fintype.card I) T L H h j ht hnt hL hl hH hh hr rd
  let r := draws j h
  have hj : 0 ≤ (j:ℝ) := by positivity
  have hc : 0 < (Fintype.card I+r-1).choose r :=
    Nat.choose_pos (by have := Fintype.card_pos (α:=I); omega)
  unfold Family
  rw [Fintype.card_prod,Fintype.card_fin,Sym.card_sym_eq_choose,Nat.cast_mul,
    Real.log_mul (by change ((Fintype.card I+r-1).choose r:ℝ) ≠ 0;positivity)
      (by unfold levels;positivity)]
  have hl0 : 0 < L := by linarith
  have c := (Real.log_le_iff_le_exp (show 0 < ((Fintype.card I+r-1).choose r:ℝ)
    by positivity)).mpr (choose_bound _ _ hr)
  refine (add_le_add c (level_count pos hh1)).trans ?_
  have hi' := (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ru (by positivity : 0 ≤ 4*(j+1:ℝ)*L))
  apply (add_le_add hi' le_rfl).trans
  field_simp
  nlinarith [one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ (j+1:ℝ)^2 by nlinarith) hl]

#print axioms choose_bound
#print axioms family_count
end
end Batch2

