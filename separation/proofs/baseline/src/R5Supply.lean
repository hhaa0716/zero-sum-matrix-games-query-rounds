import R5Calendar
import R5Scale

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k l D : ℕ} {s e q g B H f y : ℝ}

theorem make_root (p : Data n T B H 1) (lb : B^2*T^2 ≤ q) (ub : q ≤ n) :
    ∃ y, Settings n T B H q y := by
  have bp := p.bp
  have a : (T:ℝ)^2 ≤ q/B^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have qp : 1 ≤ q/B^2 := (one_le_pow₀ p.tr).trans a
  let y := (q/B^2)^((↑(8:ℕ):ℝ)⁻¹)
  have y1 : 1≤y := one_le_rpow qp (by positivity)
  have yy : y^8 = q/B^2 := rpow_inv_natCast_pow (by linarith) (by decide)
  have yT : (T:ℝ) ≤ y^4 := by
    have b : (T:ℝ)^2 ≤ (y^4)^2 := by rw [←pow_mul]; exact a.trans_eq yy.symm
    nlinarith only [b,Nat.cast_nonneg (α:=ℝ) T,show 0 ≤ y^4 by positivity]
  exact ⟨y,p,y1,yT,by rw [yy,mul_div_cancel₀ _ (by positivity)],ub⟩

theorem height_ok (hn : 1200 ≤ log (n:ℝ)) (np : 0<(n:ℝ)) (tp : 0<T) :
    1 ≤ height n T := by
  have a : (1:ℝ)≤T := by exact_mod_cast tp
  have b : log (n:ℝ) ≤ log (2*n:ℝ) := log_le_log np (by linarith)
  have g : 1200 ≤ W n T :=
    (hn.trans b).trans (le_mul_of_one_le_left (by linarith) a)
  exact ((le_log_iff_exp_le (by linarith : 0<W n T)).mpr
    (by linarith [exp_one_lt_d9] : exp 1 ≤ W n T)).trans (Nat.le_ceil _)

theorem settings :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (s q : ℝ),
      2*log (log n)/log n ≤ s → s<1/2 → 10^21*(1/s^2) ≤ q → q ≤ n →
      let T := time s
      let K := size n T
      let H := (n:ℝ)^(1-(1/2-1/4)/2:ℝ)
      Staged n T K ∧ Seeding n T K ⌈H⌉₊ H (1/32) ∧ (T:ℝ)*stageRisk n K ≤ 1/32 ∧
      0<s ∧ ∃ y, Settings n T (10^7) H q y := by
  have x : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have a := supply (by norm_num : (0:ℝ)<1/4) (by norm_num) (by norm_num : (0:ℝ)<1/32)
  have b := available (by norm_num : (0:ℝ)<1/4) (by norm_num) (by norm_num : (16:ℝ)≤10^7)
  filter_upwards [a,b,x.eventually (eventually_ge_atTop 1200),
    Matched.dominates (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)<1)] with n aa bb hn grow
  intro _ s q hs hs1 hq ub
  obtain ⟨sp,sN,_⟩ := base_conditions hn hs
  have np : 0<(n:ℝ) := by exact_mod_cast NeZero.pos n
  have lo : (n:ℝ)^(-(1/4:ℝ)) ≤ s := by
    rw [rpow_neg np.le,inv_le_iff_one_le_mul₀ (by positivity)]
    rw [one_mul] at grow
    linarith only [sN,mul_le_mul_of_nonneg_left grow sp.le]
  obtain ⟨stage,seed,small⟩ := aa s lo (by linarith)
  refine ⟨stage,seed,small,sp,?_⟩
  have tp : 0<time s := Nat.ceil_pos.mpr (by positivity)
  have p := bb s lo (by linarith) 1 le_rfl (height_ok hn np tp)
  have hi : (time s:ℝ) ≤ 65/s := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64/s)).le.trans
    (by field_simp;linarith)
  apply make_root p _ ub
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
  rw [div_pow,←mul_one_div] at h
  linarith only [h,hq,show 0 ≤ 1/s^2 by positivity]

theorem rounds_actual (p : Settings n (time s) (10^7) H q y) (hs : 0<s) (hs1 : s<1/2) :
    let T := time s
    (cycle T (reviews n T (10^7)) (brief n T (10^7) y) (period n T y):ℝ) ≤
      10^21*(depth n q:ℝ)/s ∧ 10/(T:ℝ) ≤ s/4 := by
  have b := Nat.cast_le (α:=ℝ) |>.mpr p.total_rounds
  push_cast at b
  have u := star_bound (by norm_num : (0:ℝ)≤10^7)
  have hi : (time s:ℝ) ≤ 65/s := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64/s)).le.trans
    (by field_simp;linarith)
  have lo : 64/s ≤ (time s:ℝ) := Nat.le_ceil _
  have tp := p.tp
  refine ⟨b.trans ?_,?_⟩
  · apply le_trans (mul_le_mul hi (mul_le_mul_of_nonneg_right
      (by linarith : 4500+3*(RoundBudget.star (10^7):ℝ) ≤ 10^9)
      (Nat.cast_nonneg (α:=ℝ) (depth n q))) (by positivity) (by positivity))
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs.le
    linarith [Nat.cast_nonneg (α:=ℝ) (depth n q)]
  · rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hs).mp lo]

#print axioms make_root
#print axioms settings
#print axioms rounds_actual
end
end Review.Fine

