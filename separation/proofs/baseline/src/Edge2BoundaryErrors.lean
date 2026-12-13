import Edge2BoundaryRates
import Edge2BoundaryFinite

namespace Edge2.Coarse.Stair.Boundary
open Real Filter
noncomputable section

theorem enoughSize {w z L M b g : ℝ} (hw : 0<w) (hz : 2 ≤ z) (hzw : 2 ≤ z*w)
    (hzL : z ≤ L) (hL : 200000*L^3 ≤ exp (L/2)) (hLM : exp L = M)
    (hM : 200000*M^3 ≤ exp (M/2)) (hb : b ≤ 6*log z) (hg : w/2 ≤ g) :
    4*b ≤ M ∧ 32*M ≤ exp (M/2)*w^2 ∧ 16000*b/g ≤ exp (L/2) := by
  have pl : 0 < L := by linarith
  have pm : 0 < M := by linarith [Real.exp_pos L]
  have eql : L ≤ M := by linarith [Real.add_one_le_exp L]
  have le : b ≤ 6*L := by linarith [Real.log_le_sub_one_of_pos (show 0 < z by linarith)]
  have h2 : L^2 ≤ L^3 := by nlinarith [mul_le_mul_of_nonneg_right hzL (sq_nonneg L)]
  have h3 : L ≤ L^3 := by nlinarith
  have h4 : exp (L/2) ≤ M :=
    (Real.exp_le_exp.mpr (show L/2 ≤ L by linarith)).trans_eq hLM
  have pw : 2 ≤ L*w := hzw.trans (mul_le_mul_of_nonneg_right hzL hw.le)
  have pw' := pw.trans (mul_le_mul_of_nonneg_right eql hw.le)
  refine ⟨by linarith,?_,?_⟩
  · have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) pw' 2
    linarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg w),
      mul_le_mul_of_nonneg_left sq pm.le,pm]
  · rw [div_le_iff₀ (by linarith)]
    have big : 200000*L^2 ≤ exp (L/2) := by linarith
    linarith only [le,mul_le_mul_of_nonneg_right big hw.le,mul_le_mul_of_nonneg_left pw pl.le,
      mul_le_mul_of_nonneg_left hg (Real.exp_pos (L/2)).le,pl]

theorem select {n D : ℕ} {w v u z : ℝ} (hn : 0 < n) (hl : 2000 ≤ log n)
    (h1 : 200000*(log n)^3 ≤ exp (log n/2))
    (h2 : 200000*(log (log n))^3 ≤ exp (log (log n)/2))
    (hz : 2 ≤ z) (hz' : z ≤ log (log n)) (hw : 0<w) (hw' : w ≤ 1/16)
    (hzw : 2 ≤ z*w) (hg : w/2 ≤ (1-w)*(1-v)-u)
    (hb : tension (rates w) ≤ 6*log z)
    (dpow : (D:ℝ)*tension (rates w) ≤ log (log n)/4) :
    ∃ (k : ℕ) (p : ℝ), 0<k ∧ Strict p ∧ loss (rates w) p u v n D +
      (smoothError n n k (rates w) p + error n n D (rates w)) ≤ 5/12 := by
  let r := rates w
  have hr := valid hw hw'
  have ha := tensionGe r
  have pos : 0 < log n := by linarith
  obtain ⟨a,b,c⟩ := enoughSize hw hz hzw hz' h2 (exp_log pos) h1 hb hg
  obtain ⟨k,hk,khi,klo,kpow⟩ := step ha a
  have hn0 : 0 < (n:ℝ) := by positivity
  have hkn : (k:ℝ) ≤ n := khi.trans (by linarith [log_le_sub_one_of_pos hn0])
  have gap : r.q*(1-v)>u := by change (1-w)*(1-v)>u;linarith
  obtain ⟨p,hp,hpk,hcost⟩ := allowed hr gap hn0 (by exact_mod_cast hk) hkn klo dpow pos c
  have smooth := smoothSmall hr hn0 (by linarith) kpow b hpk
  have thick := tiny hr hn0 hl dpow
  refine ⟨k,p,hk,hp,?_⟩
  linarith only [hcost,smooth,thick]
#print axioms select
end
end Edge2.Coarse.Stair.Boundary