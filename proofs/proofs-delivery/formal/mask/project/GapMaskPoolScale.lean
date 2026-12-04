import GapTierNumbers
import GapTierFirst

/-! Both the first-pool length and the number of columns made free in the
one-stage test fit the sizes of the inverse-logarithmic multiscale sampler. -/
namespace Paper01.GapMaskPoolScale
open Filter GapTierCost GapTierParams
noncomputable section

private theorem far {K : ℝ} (hk : 0<K) :
    ∀ᶠ n : ℕ in atTop,
      x n ^ 6 ≤ (1/(96*K^2))*(n:ℝ)^(4/5:ℝ) := by
  have est := (isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ) (by norm_num : 0<(4/5:ℝ))).def
    (show 0<1/(96*K^2) by positivity)
  have := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually est
  filter_upwards [this] with n h
  have h' : |(Real.log n)^(6:ℕ)| ≤ (1/(96*K^2))*|(n:ℝ)^(4/5:ℝ)| := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs] using h
  rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (4/5:ℝ))] at h'
  exact (le_abs_self _).trans h'

theorem sizes_at {eps K : ℝ} {n : ℕ} (p : Numbers eps K n)
    (growth : x n ^ 6 ≤ (1/(96*K^2))*(n:ℝ)^(4/5:ℝ)) :
    16 ≤ ds eps K n 0 ∧ 16*(ds eps K n 0 + extra eps K n) ≤ n := by
  have hn : (0:ℝ)<n := by exact_mod_cast p.n_pos
  have hn1 : (1:ℝ)≤n := by exact_mod_cast p.n_pos
  have k1 : 1≤K := by linarith [p.K_large]
  have kp : 0<K := by linarith
  have hx := p.x_one
  have hy := p.y_one
  have yx : y n ≤ x n := Real.log_le_self (by linarith : 0 ≤ x n)
  have ex : Real.exp (2*(x n/10)) = (n:ℝ)^(1/5:ℝ) := by
    rw [Real.rpow_def_of_pos hn]; unfold x; congr 1; ring
  have np : 1 ≤ (n:ℝ)^(1/5:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have xe : 1 ≤ x n ^ 2 := one_le_pow₀ hx
  have ye : 1 ≤ y n ^ 3 := one_le_pow₀ hy
  have se : 1 ≤ Real.exp (2*scale eps n 0) := Real.one_le_exp (by
    linarith [GapTierPhysical.scale_lower p 0])
  have dmin : (16:ℝ) ≤ K*Real.exp (2*scale eps n 0)*x n^2*y n^3 := by
    calc
      _ ≤ K := by linarith [p.K_large]
      _ ≤ _ := by
        calc K ≤ K*Real.exp (2*scale eps n 0) := le_mul_of_one_le_right kp.le se
             _ ≤ _ * x n^2 := le_mul_of_one_le_right (by positivity) xe
             _ ≤ _ * y n^3 := le_mul_of_one_le_right (by positivity) ye
  have baseMin := dmin.trans (Nat.le_ceil _)
  refine ⟨by exact_mod_cast baseMin,?_⟩
  have smaller : ds eps K n 0 ≤ large K n := by
    apply Nat.ceil_mono
    have t : scale eps n 0 ≤ x n/10 := min_le_right _ _
    gcongr
  have yK : 1≤K*y n := one_le_mul_of_one_le_of_one_le k1 hy
  have hh : 1+(layers K n:ℝ) ≤ 3*K*y n := by
    have ceilB := Nat.ceil_lt_add_one (by linarith : 0 ≤ K*y n)
    change 1+(⌈K*y n⌉₊:ℝ) ≤ _
    linarith
  have lbase : 1≤K*(n:ℝ)^(1/5:ℝ)*x n^2*y n^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le k1 np) xe) ye
  have hl : (large K n:ℝ) ≤ 2*(K*(n:ℝ)^(1/5:ℝ)*x n^2*y n^3) := by
    unfold large draws; rw [ex]
    have cb := Nat.ceil_lt_add_one (le_trans zero_le_one lbase)
    linarith
  have cnt : ds eps K n 0 + extra eps K n ≤ (1+layers K n)*large K n := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add smaller p.extra_bound
  have count := (Nat.cast_le (α:=ℝ)).mpr cnt
  push_cast at count
  have upper : 16*((ds eps K n 0:ℝ)+(extra eps K n:ℝ)) ≤ (n:ℝ) := by
    calc
      _ ≤ 16*((3*K*y n)*(2*(K*(n:ℝ)^(1/5:ℝ)*x n^2*y n^3))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact count.trans (mul_le_mul hh hl (Nat.cast_nonneg _) (by positivity))
      _ ≤ 16*((3*K*x n)*(2*(K*(n:ℝ)^(1/5:ℝ)*x n^2*x n^3))) := by gcongr
      _ = (96*K^2)*(n:ℝ)^(1/5:ℝ)*(x n^6) := by ring
      _ ≤ (96*K^2)*(n:ℝ)^(1/5:ℝ)*((1/(96*K^2))*(n:ℝ)^(4/5:ℝ)) := by gcongr
      _ = (n:ℝ)^(1/5:ℝ)*(n:ℝ)^(4/5:ℝ) := by field_simp
      _ = n := by rw [← Real.rpow_add hn]; norm_num
  exact_mod_cast upper

theorem scheduled (eps : ℝ) (he : 0<eps) :
    ∀ᶠ n : ℕ in atTop, Numbers eps (choice eps) n ∧
      16 ≤ ds eps (choice eps) n 0 ∧ 16*(ds eps (choice eps) n 0 + extra eps (choice eps) n) ≤ n := by
  have k := (constants he).1
  filter_upwards [concrete eps he, far (by linarith : 0 < choice eps)] with n p g
  exact ⟨p,sizes_at p g⟩

def freeCols {eps K : ℝ} {n : ℕ} (z : GapTierFirst.Pool eps K n) : Finset (Fin n) :=
  Finset.univ.image z.smallCols ∪ Finset.univ.image z.largeCols

theorem freeCols_card {eps K : ℝ} {n : ℕ} (z : GapTierFirst.Pool eps K n) :
    (freeCols z).card ≤ ds eps K n 0 + extra eps K n := by
  have h := Finset.card_union_le (Finset.univ.image z.smallCols) (Finset.univ.image z.largeCols)
  apply h.trans
  apply add_le_add
  · simpa using (Finset.card_image_le (f:=z.smallCols) (s:=Finset.univ))
  · apply (Finset.card_image_le (f:=z.largeCols) (s:=Finset.univ)).trans_eq
    exact Finset.card_univ.trans (Fintype.card_fin (GapExecLayout.total (GapTierFirst.sizes eps K n)))

theorem actual (eps : ℝ) (he : 0<eps) :
    ∀ᶠ n : ℕ in atTop, Numbers eps (choice eps) n ∧
      16 ≤ ds eps (choice eps) n 0 ∧ ds eps (choice eps) n 0 ≤ n ∧
        ∀ z : GapTierFirst.Pool eps (choice eps) n, 16*(freeCols z).card ≤ n := by
  filter_upwards [scheduled eps he] with n h
  obtain ⟨p,low,full⟩ := h
  refine ⟨p,low,by omega,fun z => ?_⟩
  exact (Nat.mul_le_mul_left 16 (freeCols_card z)).trans full

#print axioms scheduled
#print axioms actual
end
end Paper01.GapMaskPoolScale
