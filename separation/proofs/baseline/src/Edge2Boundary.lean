import Edge2BoundaryErrors
import Edge2BoundaryParams

namespace Edge2.Coarse.Stair.Boundary
open Real MeasureTheory Filter RangeProof
noncomputable section
universe a

theorem shiftLog (j : ℕ) (x : ℝ) : logN (j+1) x = log (logN j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ k ih => exact ih (log x)

theorem lower (L : ℕ) (hL : 2 ≤ L) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, x ≤ 1-1/(L:ℝ) →
    ∀ {Ω : Type a} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      (HaltingColumn n μ x Q ∨ Finds n μ x Q) →
      c*n*√(logN L n/logN (L+1) n) ≤ Q := by
  let j := L-2
  have je : L=j+2 := by unfold j;omega
  let A := (L:ℝ)
  have ha : 2 ≤ A := by unfold A;exact_mod_cast hL
  have pa : 0 < A := by linarith
  refine ⟨1/(128*4096*A^2),by positivity,?_⟩
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp logs
  have Z : Tendsto (fun n : ℕ => logN j (log (log n))) atTop atTop :=
    (diverges j).comp ll
  filter_upwards [eventually_ge_atTop 1,logs.eventually (eventually_ge_atTop 2000),
    logs.eventually growth4,ll.eventually growth4,ll.eventually (sizes j),
    ll.eventually (logsLe j),Z.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp Z).eventually (eventually_ge_atTop 2),
    (scaleLarge.comp Z).eventually (eventually_ge_atTop (4096*A^2))]
    with n hn hl h1 h2 size zle hz zl large
  let z := logN j (log (log n))
  change 2 ≤ log z at zl
  obtain ⟨d,w,v,u,hd,hw,hw',wz,hu,hx,hg,bar,dt,dd⟩ := scalar ha hz zl large
  let r := rates w
  have hr := valid hw hw'
  have hb := rateBound hw hw' hz wz (by linarith)
  obtain ⟨D,cap,bound,plan⟩ := size r d hr hb dt
  obtain ⟨k,p,hk,hp,errors⟩ := select hn hl h1 h2 hz zle hw hw' wz hg hb bound
  have barrier : u < v/(8*d)+((j+1:ℕ):ℝ)*v := by
    have e : ((j+1:ℕ):ℝ) = A-1 := by unfold A;rw [je];push_cast;ring
    rwa [e]
  have gap : r.q*(1-v) > u := by change (1-w)*(1-v)>u;linarith
  have c : Config r p u v d D (j+1) := ⟨hr,hp,hd,hu,gap,cap,barrier,plan⟩
  intro x xle Ω m μ prob Q alg
  have hx' : r.p+r.e+x ≤ u := (add_le_add le_rfl xle).trans hx
  apply le_trans _ (finite hn hk c hx' errors alg)
  rw [shiftLog,show logN L n = z by rw [je];rfl]
  change √(z/log z)/(4096*A^2) ≤ d at dd
  rw [div_le_iff₀ (by positivity)] at dd
  field_simp
  linarith only [dd,mul_le_mul_of_nonneg_left dd (Nat.cast_nonneg (α:=ℝ) n)]
#print axioms lower
end
end Edge2.Coarse.Stair.Boundary