import GapTierParams
import GapTierPrecision
import GapTierBalance

namespace Paper01.GapTierParams
open GapTierCost Filter
noncomputable section

def choice (eps : ℝ) := 10000 + (320*coeff eps)^2 + 1024/Real.sqrt (c eps) + 256*Real.sqrt (c eps)

theorem constants {eps : ℝ} (_he : 0<eps) : 6150≤choice eps ∧
    (320*coeff eps)^2 ≤ choice eps ∧ 1024/Real.sqrt (c eps) ≤ choice eps ∧
    256*Real.sqrt (c eps) ≤ choice eps := by
  unfold choice
  have p1 := sq_nonneg (320*coeff eps)
  have p2 : 0≤1024/Real.sqrt (c eps) := by positivity
  have p3 := Real.sqrt_nonneg (c eps)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [p1,p2,p3]

theorem base_event (eps K : ℝ) (he : 0<eps) : ∀ᶠ n : ℕ in atTop,
    0<n ∧ 1≤x n ∧ 1≤y n ∧ Real.log (4*K) ≤ y n ∧
    1024≤a eps n ∧ a eps n < x n/10 ∧ 6*y n ≤ x n ∧ 100*(K+1)^2 ≤ x n := by
  have hc : 0<c eps := by unfold c; positivity
  have hden : 0<20*(c eps+1) := by positivity
  have xt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have yt := Real.tendsto_log_atTop.comp xt
  have sm := xt.eventually (Real.isLittleO_log_id_atTop.bound (show 0<1/(20*(c eps+1)) by positivity))
  filter_upwards [eventually_ge_atTop 1,xt.eventually_ge_atTop 1,yt.eventually_ge_atTop 1,
    yt.eventually_ge_atTop (Real.log (4*K)),yt.eventually_ge_atTop (1024/c eps),
    xt.eventually_ge_atTop (100*(K+1)^2),sm] with n hn hx hy hlog ha hxK sm
  change 1≤x n at hx
  change 1≤y n at hy
  change 1024/c eps ≤ y n at ha
  have hx0 : 0≤x n := by linarith
  have hy0 : 0≤y n := by linarith
  change ‖y n‖ ≤ _ * ‖x n‖ at sm
  rw [Real.norm_eq_abs,abs_of_nonneg hy0,Real.norm_eq_abs,abs_of_nonneg hx0,one_div_mul_eq_div] at sm
  have sm' := (le_div_iff₀ hden).mp sm
  refine ⟨hn,hx,hy,hlog,?_,?_,?_,hxK⟩
  · simpa [a,mul_comm] using (div_le_iff₀ hc).mp ha
  · unfold a; nlinarith only [sm',hy,mul_nonneg hc.le hy0]
  · nlinarith only [sm',hy,mul_nonneg hc.le hy0]

theorem horizon {eps K : ℝ} {n : ℕ} (he : 0<eps) (hx : 1≤x n) (hy : 1≤y n)
    (hk : 1024/Real.sqrt (c eps) ≤ K) : 32*x n/B eps n ≤ (steps K n:ℝ) := by
  have hc : 0<c eps := by unfold c; positivity
  have hys : 0<y n := by linarith
  have hxs : 0<x n := by linarith
  calc
    _ = (1024/Real.sqrt (c eps))*(x n/Real.sqrt (y n)) := by
      unfold B a; rw [Real.sqrt_mul hc.le]; field_simp; ring
    _ ≤ K*(x n/Real.sqrt (y n)) := by gcongr
    _ ≤ _ := Nat.le_ceil _

theorem cut_size {eps K : ℝ} {n : ℕ} (he : 0<eps) (_hy : 0≤y n)
    (hk : 256*Real.sqrt (c eps) ≤ K) : 8192*(x n)^2*B eps n ≤ (cut K n:ℝ) := by
  have hc : 0<c eps := by unfold c; positivity
  calc
    _ = 256*Real.sqrt (c eps)*(x n)^2*Real.sqrt (y n) := by
      unfold B a; rw [Real.sqrt_mul hc.le]; ring
    _ ≤ K*(x n)^2*Real.sqrt (y n) := by gcongr
    _ ≤ _ := Nat.le_ceil _

theorem geom_caps {eps K : ℝ} {n : ℕ} (hK : 4≤K) (hx : 1≤x n) (hy : 1≤y n)
    (ha : 2≤a eps n) (hz : a eps n ≤ x n/10) :
    ds eps K n 0 = small eps K n ∧ extra eps K n ≤ layers K n * large K n ∧
    (D eps n:ℝ) ≤ 5*y n ∧ b eps n 1 = B eps n/a eps n ∧
    b eps n (D eps n) = B eps n/(x n/10) := by
  have ha' : 0<a eps n := by linarith
  have hx' : 0<x n := by linarith
  have h0 : scale eps n 0 = a eps n := by simp [scale,tier,min_eq_left hz]
  have hfin : scale eps n (H eps n) = x n/10 := final_tier ha' (by positivity)
  have hD : D eps n ≤ layers 4 n := layer_count (by linarith) hy hx'
  have hk : layers 4 n ≤ layers K n := Nat.ceil_mono (mul_le_mul_of_nonneg_right hK (by linarith))
  refine ⟨?_,?_,?_,by simp [b,h0],by simp [D,b,hfin]⟩
  · unfold ds; rw [h0]; rfl
  · calc
      extra eps K n ≤ ∑ _i : Fin (H eps n), large K n := Finset.sum_le_sum fun i _ => each_pool (by linarith) (by linarith) _
      _ = H eps n * large K n := by simp
      _ ≤ layers K n * large K n := by gcongr; exact (Nat.le_succ _).trans (hD.trans hk)
  · have round := Nat.ceil_lt_add_one (by linarith : 0≤4*y n)
    exact (Nat.cast_le (α:=ℝ)).mpr hD |>.trans (by change (⌈4*y n⌉₊:ℝ) ≤ _; linarith)

theorem sample_pos {eps K : ℝ} {n : ℕ} (hx : 1≤x n) (hy : 1≤y n) (hK : 0<K) :
    0<steps K n ∧ 0<cut K n ∧ ∀ i, 0<ds eps K n i := by
  have hx' : 0<x n := by linarith
  have hy' : 0<y n := by linarith
  exact ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_pos.mpr (by positivity),
    fun i => Nat.ceil_pos.mpr (by positivity)⟩

#print axioms base_event
#print axioms geom_caps
end
end Paper01.GapTierParams
