import E3Advice
import E3Large
import Edge2AdviceCoarse

namespace RangeProof
open Edge2.Advice Real Filter MeasureTheory
noncomputable section
universe u

def Tiny (K H : ℕ) (hk : 0<K) :=
  ∀ {n N : ℕ} (h : K ≤ n), 4*K*N ≤ n → (10:ℝ)^20 ≤ Real.log N →
    ∀ {x a : ℝ}, 0<a → a≤1/48 → 8*(H:ℝ)*x≤a → Strong N a →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : ℝ},
    Solver (standard hk h) μ x Q → (1/3686400)*F N a ≤ Q

theorem tinyScale {H K N n : ℕ} {T s : ℝ} (hk : 0 < K) (he : K=2*H)
    (hT : 1 ≤ T) (hn : 4*K*N ≤ n) (hup : (n:ℝ) ≤ 16*K*N)
    (hl : 16*(K:ℝ) ≤ N) (hg : 1 ≤ log N) (hN : 2304*T ≤ N)
    (numeric : ∀ t : ℝ, 0 < t → t ≤ 1/48 → T ≤ (N:ℝ)*t^2 → Strong N t)
    (hs : 0 < s) (hs1 : s ≤ 1/(800*K)) :
    ∃ a : ℝ, 0<a ∧ a≤1/48 ∧ 8*(H:ℝ)*s≤a ∧ Strong N a ∧
      F n s ≤ (4*(16*K:ℝ)^5*T)*F N a := by
  have k : (1:ℝ) ≤ K := by exact_mod_cast hk
  have eq : (K:ℝ) = 2*H := by exact_mod_cast he
  have hp : 0 < (N:ℝ) := by linarith
  have p : 0 < (K:ℝ) := by linarith
  let a := max (8*(H:ℝ)*s) (√(T/N))
  have le : s ≤ a := le_trans (by nlinarith : s ≤ 8*(H:ℝ)*s) (le_max_left ..)
  have ah : a ≤ 1/48 := by
    have b := (le_div_iff₀ (by positivity : 0 < 800*(K:ℝ))).mp hs1
    apply max_le
    · nlinarith
    · exact (sqrt_le_iff).mpr ⟨by norm_num,(div_le_iff₀ hp).mpr (by linarith)⟩
  have ht : T ≤ (N:ℝ)*a^2 := by
    have t : 0 ≤ T := by linarith
    have q := pow_le_pow_left₀ (sqrt_nonneg _) (show √(T/N) ≤ a from le_max_right ..) 2
    rw [Real.sq_sqrt (by positivity)] at q
    linarith [(div_le_iff₀ hp).mp q]
  have hln : N ≤ n := (Nat.le_mul_of_pos_left N (show 0 < 4*K by omega)).trans hn
  exact ⟨a,hs.trans_le le,ah,le_max_left ..,numeric a (hs.trans_le le) ah ht,
    resize (L:=16*K) (by linarith) hT hln hup hl hg hs le (by linarith)
      (max_le_max (by nlinarith) le_rfl)⟩

theorem merge {K H : ℕ} {s0 : ℝ} (hk : 0 < K) (he : K=2*H)
    (hs0 : 0<s0) (hu : 1/(K:ℝ)+s0 < 1/2) (tiny : Tiny.{u} K H hk) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K≤n, ∀ s : ℝ, 0<s → s≤s0 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      Solver (standard hk h) μ s Q → c*F n s ≤ Q := by
  obtain ⟨c,hc,E⟩ := Edge2.Advice.coarse.{u} K hk hs0 hu
  obtain ⟨T,hT,B⟩ := strongNumeric
  have kp : 0 < (K:ℝ) := by exact_mod_cast hk
  have tp : 0 < T := by linarith
  let L : ℝ := 4*(16*K:ℝ)^5*T
  let R : ℝ := 40000000*(K:ℝ)^3
  have pl : 0<L := by unfold L;positivity
  have pr : 0<R := by unfold R;positivity
  let d := min ((1/3686400)/L) (c/R)
  have pd : 0<d := lt_min (by positivity) (by positivity)
  refine ⟨d,pd,?_⟩
  let N := fun n : ℕ => n/(4*K)
  have largeN : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a*(4*K))] with m hm
    exact (Nat.le_div_iff_mul_le (by omega : 0<4*K)).mpr hm
  have nat : Tendsto (fun m : ℕ => (N m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp largeN
  have logs : Tendsto (fun m : ℕ => log (N m)) atTop atTop := Real.tendsto_log_atTop.comp nat
  filter_upwards [largeN.eventually E,largeN.eventually B,
    nat.eventually (eventually_ge_atTop (16*(K:ℝ))),
    nat.eventually (eventually_ge_atTop (2304*T)),logs.eventually (eventually_ge_atTop (10^20)),
    logs.eventually (eventually_ge_atTop (1000000*(K:ℝ)^2)),largeN.eventually (eventually_ge_atTop 1)]
    with m e b hl ht hg hf hN
  have lower : 4*K*N m ≤ m := Nat.mul_div_le m _
  have up : (m:ℝ) ≤ 16*K*N m := by
    have a : m < (N m+1)*(4*K) := (Nat.div_lt_iff_lt_mul (by omega : 0<4*K)).mp (Nat.lt_succ_self _)
    have t : m ≤ 16*K*N m := by nlinarith
    exact_mod_cast t
  intro h s hs hs1 Ω inst μ prob q alg
  by_cases fs : s ≤ 1/(800*(K:ℝ))
  · obtain ⟨a,ha,ha1,ha2,f,g⟩ := tinyScale hk he hT lower up hl (by linarith) ht b hs fs
    apply le_trans _ (tiny h lower hg ha ha1 ha2 f alg)
    have dl := (le_div_iff₀ pl).mp (show d ≤ (1/3686400)/L from min_le_left ..)
    have nn : 0 ≤ F (N m) a := by
      have p : 0 ≤ RangeProof.D (N m) a := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
    apply (mul_le_mul_of_nonneg_left g pd.le).trans
    change d*(L*_) ≤ _
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right dl nn
  · have nr : K+N m ≤ m := by nlinarith
    have nc : N m ≤ m/K := (Nat.le_div_iff_mul_le hk).mpr (by nlinarith)
    apply le_trans _ (e m h nr nc s hs1 μ alg)
    have dr := (le_div_iff₀ pr).mp (show d ≤ c/R from min_le_right ..)
    have nn := log_nonneg (show 1 ≤ log (N m) by linarith)
    apply (mul_le_mul_of_nonneg_left (large hk up hl hf (not_le.mp fs).le) pd.le).trans
    change d*(R*_*_) ≤ _
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dr (Nat.cast_nonneg _)) nn

#print axioms tinyScale
#print axioms merge
end
end RangeProof

