import M5Tax

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k : ℕ} {s e q g B H ρ α : ℝ}


theorem available (ha : 0<α) (ha' : α<1/2) (hb : 16 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, (n:ℝ)^(-α)≤s → s<1 → ∀ g:ℝ,
    1 ≤ g → g ≤ height n (time s) →
    Data n (time s) B ((n:ℝ)^(1-(1/2-α)/2)) g := by
  let ν := (1/2-α)/2
  have bp : 0 < B := by linarith
  have vp : 0 < ν := by unfold ν;linarith
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop B), Matched.dominates vp bp] with n hn hl lt
  intro s hs u g hg gh
  change B ≤ log n at hl
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have np : 0 < (n:ℝ) := by linarith
  obtain ⟨ht,hu,_⟩ := at_time h hs u
  refine ⟨hb,hl,hn,ht,hu.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h ha'.le) (by norm_num)),hg,gh,?_,?_⟩
  · apply le_trans ((le_mul_of_one_le_right bp.le (by linarith : 1≤log n)).trans lt)
    exact Real.rpow_le_rpow_of_exponent_le h (by unfold ν;linarith)
  · rw [mul_right_comm]
    apply (mul_le_mul_of_nonneg_right lt (by positivity : 0 ≤ (n:ℝ)^(1-(1/2-α)/2))).trans_eq
    rw [←rpow_add np,show ν + (1-(1/2-α)/2)=1 by unfold ν;ring, rpow_one]

theorem Data.accuracy (p : Data n T B H g)
    (small : (T:ℝ)*stageRisk n (size n T) ≤ e)
    (ok : 2*e+30000/B ≤ ρ) :
    let u := p.tune
    e + (2*(n:ℝ)/(n:ℝ)^4 + 2*u.d + u.P*(⌈H⌉₊+2:ℝ)+u.high*T*H) +
      T*(stageRisk n (size n T) + u.c*Engine.stageCost n T (size n T) (slots n) +
        (2*n*(u.low+u.P*shrink u.L+u.c*u.m)+2*(64/u.m))) ≤ ρ := by
  dsimp only
  apply le_trans _ ok
  apply le_of_mul_le_mul_left _ p.bp
  rw [mul_add B (2*e),mul_div_cancel₀ _ p.bp.ne']
  obtain ⟨a,b,c,d⟩ := p.small_cost
  obtain ⟨f,g',h,i⟩ := p.high_cost
  linarith only [a,b,c,d,f,g',h,i,p.pass_cost,mul_le_mul_of_nonneg_left small p.bp.le]

theorem bounds {s : ℝ} (p : Data n (time s) B H g) (hs : 0<s) (hu : s<1) :
    ((time s*(4096+(1+steps n (time s) g)):ℕ):ℝ) ≤
      300000*(1+(RoundBudget.star (W n (time s)):ℝ)-RoundBudget.star g)/s ∧
    bill n (time s) B g ≤ 4225*B^2*n/s^2*g ∧ 6/(time s:ℝ) ≤ s/4 := by
  have lo : 64/s ≤ (time s:ℝ) := Nat.le_ceil _
  have hi : (time s:ℝ) ≤ 65/s := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64/s)).le.trans
    (by field_simp;linarith)
  have sl := star_mono (p.gu.trans p.hcap.2)
  refine ⟨?_,?_,?_⟩
  · let a := RoundBudget.star (W n (time s))
    have h : (steps n (time s) g:ℝ) = (a:ℝ)+5-RoundBudget.star g := by
      rw [steps,Nat.cast_sub (by omega)];push_cast;rfl
    push_cast
    apply (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (4096:ℝ)+(1+steps n (time s) g))).trans
    rw [h]
    field_simp
    change RoundBudget.star g ≤ a at sl
    unfold a at *
    linarith [show (RoundBudget.star g:ℝ) ≤ RoundBudget.star (W n (time s)) by exact_mod_cast sl]
  · unfold bill
    have := p.gp
    have v := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    rw [div_pow] at v
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
      (by positivity : 0 ≤ B^2*n)) (by positivity : 0 ≤ g)).trans_eq
    ring
  · have t := p.tp
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hs).mp lo]

#print axioms Data.accuracy
#print axioms bounds
#print axioms available
end
end Review.Fine
