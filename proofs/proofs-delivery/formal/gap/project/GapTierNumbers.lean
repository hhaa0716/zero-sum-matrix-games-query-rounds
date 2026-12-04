import GapTierNumerics
import GapTierRisk
import GapRadScale

namespace Paper01.GapTierParams
open GapTierCost Filter
noncomputable section

theorem concrete (eps : ℝ) (he : 0<eps) : ∀ᶠ n : ℕ in atTop, Numbers eps (choice eps) n := by
  let K := choice eps
  obtain ⟨hKL,hKm,hKT,hKk⟩ := constants he
  filter_upwards [base_event eps K he] with n h
  obtain ⟨hn,hx,hy,hlog,ha0,hz,h6,hbig⟩ := h
  have hpos : 0<x n := by linarith
  have hyp : 0<y n := by linarith
  have hkp : 0<K := by dsimp [K]; linarith
  have hK : 6150≤K := hKL
  have ha : 0<a eps n := by linarith
  have hb : 1≤B eps n := by
    unfold B; apply (le_div_iff₀ (by norm_num : (0:ℝ) < 32)).mpr
    apply (Real.le_sqrt_of_sq_le ?_)
    norm_num; exact ha0
  have hbp : 0<B eps n := by linarith
  have hD : 0<D eps n := Nat.zero_lt_succ _
  have Dpos : 0<(D eps n:ℝ) := by exact_mod_cast hD
  obtain ⟨hT,hk,hds⟩ := sample_pos (eps:=eps) hx hy hkp
  obtain ⟨d0,dl,dsmall,b0,bend⟩ := geom_caps (eps:=eps) (by linarith : 4≤K) hx hy (by linarith) hz.le
  have horizon' := horizon he hx hy hKT (n:=n)
  have kline := cut_size he hyp.le hKk (n:=n)
  have W : 0≤widthC eps := by unfold widthC; positivity
  have cf : 0<coeff eps := by unfold coeff; linarith
  refine ⟨he,hK,hn,hx,hy,hlog,by linarith,hz,hb,hD,hT,hk,hds,d0,dl,?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [(div_le_iff₀ hbp).mp horizon',hx]
  · rw [b0,bend]; unfold B
    have hu := unknown_payoff hpos ha
    unfold delta error
    linarith only [hu, show 2*(1/(64*x n))+(1/(4*x n))/4 ≤ 1/x n/4 by field_simp; linarith]
  · unfold perTier delta; apply le_of_eq; field_simp
  · intro i w hw
    have s2 : Real.sqrt 2≤2 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
    have s6 : Real.sqrt 6≤3 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
    have U : Real.sqrt 2*(2*widthC eps+Real.sqrt 6) ≤ coeff eps := by unfold coeff; gcongr
    have scal := GapRad.scale_radius (k:=(ds eps K n i:ℝ)) hyp.le (Real.exp_pos (scale eps n i)).le
      (show (0:ℝ)≤6 by norm_num) hw (le_refl (6*y n)) U
    exact scal.trans (GapTierPrecision.cover_precision hpos hyp cf Dpos dsmall (by convert hKm using 1; ring))
  · have p := GapTierRisk.posterior hpos hb horizon' h6 kline
    unfold weight alpha error
    calc
      _ = 2*(x n+(steps K n:ℝ)*((256*x n*B eps n)^2/(8*(cut K n:ℝ))+Real.log 2)+Real.log (1/Real.exp (-6*y n))) := by ring
      _ ≤ 2*((256*x n*B eps n)*(steps K n:ℝ)/(32*x n)) := by gcongr
      _ = _ := by field_simp; ring
  · have hyx : y n ≤ x n := Real.log_le_self hpos.le
    have hs1 := Real.one_le_sqrt.mpr hy
    have hs0 : 0<Real.sqrt (y n) := by positivity
    have hTcap : (steps K n:ℝ) ≤ 2*K*x n := by
      have ceilB := Nat.ceil_lt_add_one (show 0≤K*(x n/Real.sqrt (y n)) by positivity)
      calc
        _ ≤ K*(x n/Real.sqrt (y n))+1 := ceilB.le
        _ ≤ K*x n+1 := by gcongr; exact div_le_self hpos.le hs1
        _ ≤ _ := by nlinarith [one_le_mul_of_one_le_of_one_le (show 1≤K by linarith) hx]
    have pilot := GapTierPilotScale.finite (n:=n) hx hy hK
    have size := (Nat.cast_le (α:=ℝ)).mpr pilot.mesh_cap
    push_cast at size
    have mcap : (GapTierPilotScale.mesh n:ℝ)+1 ≤ 2*K*x n := by
      apply size.trans
      have raw := Nat.ceil_lt_add_one (show 0≤K*Real.sqrt (y n) by positivity)
      calc
        _ ≤ K*Real.sqrt (y n)+1 := raw.le
        _ ≤ K*x n+1 := by gcongr; exact (Real.sqrt_le_iff.mpr ⟨hpos.le,by nlinarith [sq_nonneg (x n-1)]⟩)
        _ ≤ _ := by nlinarith [one_le_mul_of_one_le_of_one_le (show 1≤K by linarith) hx]
    have bound := GapTierRisk.union_bound (x:=x n) (y:=y n) (Bnd:=K) (D:=(D eps n:ℝ))
      (T:=(steps K n:ℝ)) (M:=(GapTierPilotScale.mesh n:ℝ)+1) hx (by linarith) rfl hyx hbig
      Dpos.le dsmall (by positivity) hTcap (by positivity) mcap
    unfold alpha; convert bound using 1; ring

/-- A single constant works before the dimension or the input matrix is fixed. -/
theorem eventually_numbers (eps : ℝ) (he : 0<eps) :
    ∃ K : ℝ, 6150≤K ∧ ∀ᶠ n : ℕ in atTop, Numbers eps K n :=
  ⟨choice eps,(constants he).1, concrete eps he⟩

#print axioms eventually_numbers
end
end Paper01.GapTierParams
