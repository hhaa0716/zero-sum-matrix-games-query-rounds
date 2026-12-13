import M5Designated
import M5Tuning

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

open Filter
def quota (n : ℕ) := (n:ℝ)/(log n)^2
def threshold (n T : ℕ) (α : ℝ) := min ((Fine.W n T)^8) ((n:ℝ)^(1-(1/2-α)/2))

structure Pool (n T : ℕ) (α : ℝ) : Prop where
  hn : 2 ≤ n
  lg : 100 ≤ log n
  ht : 0 < T
  bound : (T:ℝ) ≤ 65*(n:ℝ)^α
  lo : α < 1/2
  sub : 100000*log n ≤ (n:ℝ)^((1/2-α)/4)
  high : 100*log n ≤ (n:ℝ)^((1:ℝ)/80)

variable {α : ℝ}
theorem pools (ha : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, (n:ℝ)^(-α) ≤ s → s < 1 → Pool n (time s) α := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (100:ℝ)),
    Matched.dominates (by linarith : 0<(1/2-α)/4) (by norm_num : (0:ℝ)<100000),
    Matched.dominates (by norm_num : (0:ℝ)<1/80) (by norm_num : (0:ℝ)<100)]
    with n hn hl sub high
  intro s hs hu
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨ht,up,_,_⟩ := at_time h hs hu
  exact ⟨hn,hl,ht,up,ha,sub,high⟩

namespace Pool
variable (p : Pool n T α)
include p

theorem nr : 1 ≤ (n:ℝ) := by exact_mod_cast (by have := p.hn;omega : 1 ≤ n)
theorem np : 0 < (n:ℝ) := zero_lt_one.trans_le p.nr
theorem lp : 0 < log n := by linarith [p.lg]
theorem tr : 1 ≤ (T:ℝ) := by exact_mod_cast p.ht
theorem wl : (T:ℝ)*log n ≤ Fine.W n T := by
  unfold Fine.W
  rw [log_mul (by norm_num) p.np.ne']
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (log_nonneg (by norm_num)))
    (Nat.cast_nonneg _)
theorem lgW : log n ≤ Fine.W n T := (le_mul_of_one_le_left p.lp.le p.tr).trans p.wl
theorem wl1 : 1 < Fine.W n T := by linarith [p.lgW,p.lg]
theorem upperT : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2) :=
  p.bound.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p.nr p.lo.le)
    (by norm_num))
theorem kl : 0<size n T := (stage_length (by linarith [p.lg]) p.ht).1
theorem kuu : (size n T:ℝ) ≤ 2500*T*log n := (stage_length (by linarith [p.lg]) p.ht).2.2
theorem slim : (n:ℝ)^(1-(1/2-α)/2) ≤ quota n := by
  have np := p.np
  have lp := p.lp
  have l : log n ≤ (n:ℝ)^((1/2-α)/4) := by linarith [p.sub]
  rw [quota,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le l 2) (by positivity :
    0 ≤ (n:ℝ)^(1-(1/2-α)/2))).trans_eq
  rw [← rpow_mul_natCast np.le,← rpow_add np,show 1-(1/2-α)/2+(1/2-α)/4*↑(2:ℕ)=1 by
    push_cast;ring,rpow_one]

theorem count : 4 ≤ quota n ∧ 10*quota n ≤ (Fine.slots n:ℝ) := by
  have np := p.np
  have lp := p.lp
  have l : (100*log n)^2 ≤ (n:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) p.high 2).trans
    rw [← rpow_mul_natCast np.le]
    exact (rpow_le_rpow_of_exponent_le p.nr (by norm_num :
      (1:ℝ)/80*↑(2:ℕ) ≤ 1)).trans_eq (rpow_one _)
  have z : 4 ≤ quota n := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have fl : (n:ℝ)/log n < (Fine.slots n:ℝ)+1 := Nat.lt_floor_add_one _
  have eq : (n:ℝ)/log n = quota n * log n := by unfold quota;field_simp
  rw [eq] at fl
  exact ⟨z,by nlinarith [p.lg]⟩

theorem cap : threshold n T α ≤ quota n ∧ (n:ℝ)/(Fine.W n T)^2 ≤ quota n := by
  exact ⟨(min_le_right ..).trans p.slim,div_le_div_of_nonneg_left p.np.le
    (pow_pos p.lp _) (pow_le_pow_left₀ p.lp.le p.lgW 2)⟩
theorem pos : 0<threshold n T α := by
  have := p.np;have := zero_lt_one.trans p.wl1
  unfold threshold;positivity

theorem seed_money :
    4*T*size n T*log n ≤ ⌈quota n⌉₊*(threshold n T α/(2*(n:ℝ))) := by
  have np := p.np
  have lp := p.lp
  have tp : 0 < (T:ℝ) := by linarith [p.tr]
  unfold threshold
  rcases min_choice ((Fine.W n T)^8) ((n:ℝ)^(1-(1/2-α)/2)) with h|h
  · rw [h]
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    unfold quota
    field_simp
    have a := pow_le_pow_left₀ (mul_pos tp lp).le p.wl 8
    have b : (20000:ℝ) ≤ (T:ℝ)^6*(log n)^4 := by
      apply le_trans _ (mul_le_mul (one_le_pow₀ p.tr) (pow_le_pow_left₀ (by norm_num) p.lg 4)
        (by norm_num) (by positivity))
      norm_num
    linarith only [a,mul_le_mul_of_nonneg_right b (by positivity : 0≤(T:ℝ)^2*(log n)^4),
      mul_le_mul_of_nonneg_right p.kuu (by positivity : 0 ≤ (T:ℝ)*(log n)^3)]
  · rw [h]
    have l := p.sub.trans (rpow_le_rpow_of_exponent_le p.nr
      (show (1/2-α)/4≤(1/2-α)/2 by linarith [p.lo]))
    exact (seed_budget (by linarith [p.lg]) p.nr p.ht p.bound l).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono p.slim)) (by positivity))

theorem load [NeZero n] :
    Staged n T (size n T) ∧
    Seeding n T (size n T) ⌈quota n⌉₊ (threshold n T α) (1/n) :=
  ⟨staged (by linarith [p.lg]) p.ht p.high p.upperT,
    seeding (seed_risk (by linarith [p.lg]) p.nr p.ht p.kl p.seed_money)⟩

#print axioms load
#print axioms count
end Pool
end
end Review.Scan
