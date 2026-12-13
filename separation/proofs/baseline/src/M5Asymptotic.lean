import M5Stages
import M5Seed

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

open Filter

theorem cheap (hn : 10 ≤ log n) (h1 : 1 ≤ (n:ℝ))
    (hl : 100*log n ≤ (n:ℝ)^((1:ℝ)/80))
    (ht : 0<T) (hu : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2)) :
    (T:ℝ)*stageRisk n (size n T) ≤ 4000/log n := by
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < log n := by linarith
  have k := (stage_length hn ht).2.2
  have v := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,←rpow_mul_natCast np.le,show (1:ℝ)/2*↑(2:ℕ)=1 by norm_num,rpow_one] at v
  have l : (100*log n)^2 ≤ (n:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hl 2).trans
    rw [←rpow_mul_natCast np.le]
    exact (rpow_le_rpow_of_exponent_le h1 (by norm_num :
      (1:ℝ)/80*↑(2:ℕ) ≤ 1)).trans_eq (rpow_one _)
  unfold stageRisk
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) lp]
  linarith only [mul_le_mul_of_nonneg_right l np.le,
    mul_le_mul_of_nonneg_right v (sq_nonneg (log n)),mul_le_mul_of_nonneg_right k
    (by positivity : 0 ≤ (T:ℝ)*log n),sq_nonneg (n:ℝ)]

theorem seed_risk {H : ℝ} (hn : 10 ≤ log n) (h1 : 1 ≤ (n:ℝ))
    (ht : 0<T) (hk : 0<K)
    (budget : 4*T*K*log n ≤ m*(H/(2*(n:ℝ)))) :
    (T+1:ℝ)*exp (T*K*(2*log n) - m*(H/(2*n))) ≤ 1/n := by
  have np : 0 < (n:ℝ) := by linarith
  have t : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have k : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have u : (T:ℝ) + log n ≤ 2*T*K*log n := by
    have w : 1 ≤ (T:ℝ)*K := one_le_mul_of_one_le_of_one_le t k
    have z : (T:ℝ) ≤ T*K*(log n:ℝ) :=
      (le_mul_of_one_le_right (by positivity) k).trans (le_mul_of_one_le_right (by positivity)
        (by linarith))
    linarith [mul_le_mul_of_nonneg_right w (by linarith : 0 ≤ log n)]
  apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le).trans
  rw [← exp_add,one_div,←exp_log np,←exp_neg,exp_le_exp,exp_log np]
  linarith only [u,budget]

theorem seed_budget {α : ℝ} (hn : 10 ≤ log n) (h1 : 1 ≤ (n:ℝ)) (ht : 0<T)
    (hu : (T:ℝ) ≤ 65*(n:ℝ)^α)
    (hl : 100000*log n ≤ (n:ℝ)^((1/2-α)/2)) :
    let H := (n:ℝ)^(1-(1/2-α)/2)
    4*T*size n T*log n ≤ ⌈H⌉₊*(H/(2*(n:ℝ))) := by
  let H := (n:ℝ)^(1-(1/2-α)/2)
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < log n := by linarith
  have hp : 0 < H := by unfold H;positivity
  have k := (stage_length hn ht).2.2
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil H)
    (by positivity : 0 ≤ H/(2*(n:ℝ))))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  have f : (T:ℝ)*log n*100000 ≤ 65*((n:ℝ)^α*(n:ℝ)^((1/2-α)/2)) := by
    linarith only [mul_le_mul hu hl (by positivity) (by positivity)]
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) f 2) np.le
  have eq : ((n:ℝ)^α*(n:ℝ)^((1/2-α)/2))^2*n = H*H := by
    unfold H
    rw [←rpow_add np,←rpow_mul_natCast np.le,←rpow_add np,←rpow_add_one np.ne']
    congr 1;push_cast;ring
  linarith only [v,eq,mul_le_mul_of_nonneg_right k
    (by positivity : 0 ≤ (T:ℝ)*log n*n),mul_pos hp hp]

theorem supply {α e : ℝ} (_ha : 0<α) (ha' : α<1/2) (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α)≤s → s<1 →
      let T := time s
      let K := size n T
      let ν := (1/2-α)/2
      let H := (n:ℝ)^(1-ν)
      Staged n T K ∧ Seeding n T K ⌈H⌉₊ H e ∧ (T:ℝ)*stageRisk n K ≤ e := by
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),lg.eventually (eventually_ge_atTop (10:ℝ)),
    lg.eventually (eventually_ge_atTop (4000/e)),
    Matched.dominates (by norm_num : (0:ℝ)<1/80) (by norm_num : (0:ℝ)<100),
    Matched.dominates (by linarith : 0<(1/2-α)/2) (by norm_num : (0:ℝ)<100000),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/e))]
      with n hn h0 he' hl hsmall inv
  intro _ s hs hs1
  have h1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < log n := lt_of_lt_of_le (by norm_num : (0:ℝ)<10) h0
  obtain ⟨ht,hu,_,_⟩ := at_time h1 hs hs1
  have w := hu.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 ha'.le) (by norm_num))
  refine ⟨staged h0 ht hl w, seeding ?_,(cheap h0 h1 hl ht w).trans ?_⟩
  · exact (seed_risk h0 h1 ht (stage_length h0 ht).1
      (seed_budget h0 h1 ht hu hsmall)).trans ((div_le_iff₀ np).mpr (by
        change 1/e ≤ (n:ℝ) at inv
        linarith [(div_le_iff₀ he).mp inv]))
  · change 4000/e ≤ log n at he'
    exact (div_le_iff₀ lp).mpr (by linarith [(div_le_iff₀ he).mp he'])

#print axioms supply
#print axioms cheap
end
end Review.Engine
