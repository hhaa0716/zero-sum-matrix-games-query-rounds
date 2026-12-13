import Edge2StairNumeric
import Edge2StairFinite

namespace Edge2.Coarse.Stair
open Real Filter MeasureTheory RangeProof
noncomputable section
universe a

theorem lowerAt (L : ℕ) (s u v : ℝ) {r : Rates} (hr : OK r)
    (hu : 0<u) (hx : r.p+r.e+s ≤ u) (hg : r.q*(1-v) > u)
    (hb : u < ((L+1:ℕ):ℝ)*v) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, x ≤ s →
    ∀ {Ω : Type a} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      (HaltingColumn n μ x Q ∨ Finds n μ x Q) → c*n*logN (L+2) n ≤ Q := by
  have ht := tensionGe r
  have ht0 : 0 < tension r := by linarith
  obtain ⟨c,hc,plan⟩ := depth hr L (1/(4*tension r)) (by positivity)
  refine ⟨c/128,by positivity,?_⟩
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp logs
  have sym : Tendsto (fun n : ℕ => exp (log (log n)/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (ll.atTop_div_const (by norm_num))
  filter_upwards [eventually_ge_atTop 1,logs.eventually (growth _ hr.he),
    logs.eventually (eventually_ge_atTop (4*tension r)),
    logs.eventually (eventually_ge_atTop 2000),ll.eventually plan,
    sym.eventually (eventually_ge_atTop (16000*tension r/(r.q*(1-v)-u)))]
    with n hn g kl hl pl gl
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨k,hk,khi,klo,kpow⟩ := step ht kl
  obtain ⟨d,D,hd,_,hi,lo,st⟩ := pl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hi
  have dpow : (D:ℝ)*tension r ≤ log (log n)/4 := by linarith
  have hkn : (k:ℝ) ≤ n := khi.trans (by linarith [log_le_sub_one_of_pos hn0])
  obtain ⟨p,hp,hpk,hcost⟩ := allowed hr hg hn0 (by exact_mod_cast hk) hkn klo dpow
    (by linarith [g.1]) gl
  have h1 := smoothSmall hr hn0 g.1 kpow g.2.2 hpk
  have h2 := tiny hr hn0 hl dpow
  have conf : Config r p u v d D (L+1) := ⟨hr,hp,hd,hu,hg,hb,st⟩
  intro x xle Ω m μ prob Q alg
  apply le_trans _ (finite hn hk conf (by linarith : r.p+r.e+x ≤ u)
    (by linarith only [hcost,h1,h2]) alg)
  rw [show logN (L+2) n = logN L (log (log n)) by rfl]
  linarith only [mul_le_mul_of_nonneg_left lo hn0.le]

theorem lower (L : ℕ) (hsL : 0 < L) (s : ℝ) (hs : 0<s) (hl : s < 1-1/((L:ℝ)+1)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, x ≤ s →
    ∀ {Ω : Type a} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      (HaltingColumn n μ x Q ∨ Finds n μ x Q) → c*n*logN (L+1) n ≤ Q := by
  let v := 1/((L:ℝ)+1)
  let g := 1-v-s
  have pv : 0<v := by unfold v;positivity
  have pg : 0<g := sub_pos.mpr hl
  have gl : g < 1 := by unfold g;linarith
  let r : Rates := ⟨g/16,1-g/4,g/16,g/16⟩
  have hr : OK r := by
    constructor
    · constructor <;> dsimp [r] <;> linarith
    · constructor <;> dsimp [r] <;> linarith
    · dsimp [r];linarith
    · dsimp [r];linarith
    · dsimp [r];linarith
    · unfold threshold;dsimp [r];linarith
  have e : (L:ℝ)*v = 1-v := by unfold v;field_simp;ring
  have hg : r.q*(1-v) > r.p+r.e+s := by
    have id : g=1-v-s := rfl
    dsimp [r]
    nlinarith only [id,pg,mul_pos pg pv]
  have hu : r.p+r.e+s < (L:ℝ)*v := by
    rw [e]
    dsimp [r,g]
    linarith [show s < 1-v from hl]
  cases L with
  | zero => omega
  | succ L =>
    exact lowerAt L s (r.p+r.e+s) v hr
      (add_pos (add_pos hr.hp.1 hr.he) hs) le_rfl hg hu
#print axioms lower
end
end Edge2.Coarse.Stair