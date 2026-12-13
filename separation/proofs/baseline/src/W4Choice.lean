import W4BlockSize

namespace Thin
open Real Filter
noncomputable section

theorem block_choice : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0<s → s<1 →
    (n:ℝ)^(-(1:ℝ)/1000) ≤ s →
    ∃ (M : ℕ) (P : Param n M s) (U : BlockParam P),
      4*charge P ≤ (10:ℝ)^17 * RangeProof.F n s ∧
      (3:ℝ)*⌈(M:ℝ)/U.B⌉₊ ≤ (10:ℝ)^10/s := by
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop ((10:ℝ)^12)),
    eventually_ge_atTop (1:ℕ)] with n hl hn
  intro s hs hs' h
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨M,P,hη,mCap,mTime,cost⟩ := blockStart pos hl hs hs' h
  obtain ⟨B,bp,hG,rnds⟩ := blockLength P hs hs' hl hη mTime
  let G := exp (2*P.η*B)
  have g1 : 1≤G := Real.one_le_exp (by have e := P.he;positivity)
  obtain ⟨K,δ,dl,du,low,loss,size⟩ := candidates pos hl (by linarith [P.m]) mCap g1 hG
  let U : BlockParam P := ⟨B,K,G,δ,bp,rfl,dl,du,low,loss,size⟩
  refine ⟨M,P,U,?_,rnds⟩
  have nn : 0 ≤ RangeProof.F n s := by
    have a : 0 ≤ RangeProof.D n s := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  linarith only [nn,cost]

#print axioms block_choice
end
end Thin