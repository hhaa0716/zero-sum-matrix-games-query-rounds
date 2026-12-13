import M5Size

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

open Filter

theorem at_time {α : ℝ} (hn : 1≤(n:ℝ)) (hs : (n:ℝ)^(-α) ≤ s) (hu : s < 1) :
    0 < time s ∧ (time s:ℝ) ≤ 65*(n:ℝ)^α ∧ (time s:ℝ) ≤ 65/s ∧ 64/s ≤ (time s:ℝ) := by
  have np : 0 < (n:ℝ) := by linarith
  have sp : 0<s := lt_of_lt_of_le (by positivity) hs
  have bt : (time s:ℝ) ≤ 65/s :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64/s)).le.trans (by
      field_simp;linarith)
  rw [Real.rpow_neg np.le,← one_div,div_le_iff₀ (by positivity)] at hs
  have lo : 64/s ≤ (time s:ℝ) := Nat.le_ceil _
  have p : 0 < (time s:ℝ) := lt_of_lt_of_le (by positivity) lo
  exact ⟨Nat.cast_pos.mp p,bt.trans ((div_le_iff₀ sp).mpr (by linarith)),bt,lo⟩

theorem stage_length (hn : 10 ≤ log n) (ht : 0<T) :
    0 < size n T ∧ 2048*T*log n ≤ (size n T:ℝ) ∧
      (size n T:ℝ) ≤ 2500*T*log n := by
  obtain ⟨lo,hi⟩ := length_spec hn ht
  have p : 0 < (T:ℝ)*log n := mul_pos (by positivity) (by linarith)
  have l : 0 < length n T := Nat.cast_pos.mp (p.trans_le lo)
  unfold size;push_cast
  exact ⟨by positivity,by linarith,by linarith⟩

theorem token_ok {W : Weights n} (hW : Healthy W)
    (ht : 0<T) (hn : 0<n) (hk : 0<K) (hv : 2048*T*log n ≤ (K:ℝ))
    (hl : t≤T) (i : Label n) :
    token T K t W i ∈ Set.Icc (0:ℝ) (1/8) := by
  have np : 0 < (n:ℝ) := by positivity
  have hi : W i ≤ ∑ j,W j := single_le_sum (fun j _ => zero_le_one.trans (hW.1 j)) (mem_univ i)
  have top : ∑ j,W j < (n:ℝ)^4 := (div_lt_one (by positivity)).mp hW.2
  have l := log_le_log (zero_lt_one.trans_le (hW.1 i)) (hi.trans top.le)
  rw [Real.log_pow] at l
  have pt : 0 < (T:ℝ) := by positivity
  have u : log (W i) * (32*T:ℝ)/K ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at l
    linarith only [mul_le_mul_of_nonneg_right l pt.le,hv]
  have v : (t:ℝ)/(16*T:ℝ) ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show (t:ℝ)≤T by exact_mod_cast hl]
  have f := log_nonneg (hW.1 i)
  unfold token
  exact ⟨by positivity,by linarith⟩

theorem staged [NeZero n] (hn : 10 ≤ log n) (ht : 0<T)
    (hl : 100*log n ≤ (n:ℝ)^((1:ℝ)/80)) (hu : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2)) :
    Staged n T (size n T) := by
  have p := NeZero.pos n
  have v : 1≤(n:ℝ) := by exact_mod_cast p
  obtain ⟨c,r⟩ := scale hn v ht hl hu
  obtain ⟨kp,kb,_⟩ := stage_length hn ht
  refine ⟨fun _ l _ g i => token_ok g ht p kp kb l i,?_⟩
  intro J N t h _ I ok w hw
  exact stage h ht kp rfl c r I ok w hw t

#print axioms staged
#print axioms at_time
end
end Review.Engine
