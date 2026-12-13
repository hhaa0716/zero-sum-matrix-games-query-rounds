import Edge2CoarseSmall
import Edge2CoarseFinite

namespace Edge2.Coarse
open Real Filter MeasureTheory RangeProof
noncomputable section
universe u

theorem parameters {r : Rates} (hr : OK r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ (k d : ℕ) (p : ℝ),
    0 < n ∧ 0 < k ∧ 0 < d ∧ Strict p ∧ c*n*log (log n) ≤ (n:ℝ)*d/8 ∧
    allowance r p n d + (smoothError n n k r p + coverError n n d r) ≤ 5/12 := by
  have ht := tensionGe r
  have ht0 : 0 < tension r := by linarith
  refine ⟨1/(32*tension r),by positivity,?_⟩
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp logs
  have sym : Tendsto (fun n : ℕ => exp (log (log n)/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (ll.atTop_div_const (by norm_num))
  filter_upwards [eventually_ge_atTop 1,logs.eventually (growth _ hr.he),
    logs.eventually (eventually_ge_atTop (4*tension r)),
    ll.eventually (eventually_ge_atTop (4*tension r)),
    sym.eventually (eventually_ge_atTop (4000*tension r/gap r))]
    with n hn g kl dl gl
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨k,hk,khi,klo,kpow⟩ := step ht kl
  obtain ⟨d,hd,_,dlo,dpow⟩ := step ht dl
  have hkn : (k:ℝ) ≤ n := khi.trans (by linarith [log_le_sub_one_of_pos hn0])
  obtain ⟨p,hp,hpk,hcost⟩ := allow hr hn0 (by exact_mod_cast hk) hkn klo dpow
    (by linarith [g.1]) gl
  have h1 := smoothSmall hr hn0 g.1 kpow g.2.2 hpk
  have h2 := coverSmall hr hn0 g.1 dpow g.2.1
  refine ⟨k,d,p,hn,hk,hd,hp,?_,by linarith only [hcost,h1,h2]⟩
  field_simp
  linarith

theorem coarseLower (s0 : ℝ) (hs : 0 < s0) (hs' : s0 < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s ≤ s0 →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      (HaltingColumn n μ s Q ∨ Finds n μ s Q) → c*n*log (log n) ≤ Q := by
  let r : Rates := ⟨(1/2-s0)/8,1-(1/2-s0)/2,(1/2-s0)/8,s0⟩
  have hr : OK r := by
    constructor
    · constructor <;> dsimp [r] <;> linarith
    · constructor <;> dsimp [r] <;> linarith
    · dsimp [r];linarith
    · dsimp [r];linarith
    · exact hs
    · unfold threshold;dsimp [r];linarith
  obtain ⟨c,hc,E⟩ := parameters hr
  refine ⟨c,hc,?_⟩
  filter_upwards [E] with n hn
  obtain ⟨k,d,p,hn0,hk,hd,hp,loss,bound⟩ := hn
  intro x hx Ω m μ prob Q alg
  exact loss.trans (finite hn0 hd hk hr hp hx bound alg)

#print axioms parameters
#print axioms coarseLower
end
end Edge2.Coarse