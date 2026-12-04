import CurveRationalConfidence
import CurvePhasePayoff
import CurveRoundTransfer
import CurveUniformTolerance
import CurvePhysicalUniform

/-! One threshold in the physical dimension works for every precision in
the interval [1/log n, 1]. The public rule and the private law precede the
input quantifier, with joint success probability at least five sixths. -/
namespace Paper01.CurveRationalConfidence
open Filter
noncomputable section

theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, 1/Real.log n ≤ τ → τ ≤ 1 →
      ∃ R Q : ℕ, (∀ [NeZero n], Available n τ R Q) ∧
        (R:ℝ) ≤ 4100/τ ∧
        (Q:ℝ) ≤ min ((n:ℝ)^2) (24600*n*Real.log n/τ^2) := by
  filter_upwards [CurvePhysicalUniform.resources] with n hn
  obtain ⟨hx,params⟩ := hn
  intro τ hτ hτ1
  obtain ⟨hpos,hle,B,k,l,hB,hk,hl,ht,hp,hr,hq⟩ := params τ hτ hτ1
  let d := CurveLiftTolerance.phases n
  have hd : 1 ≤ d := (CurveLiftTolerance.budget hx).1
  obtain ⟨hv,hg⟩ := uniform_tolerance hx hτ
  let bill := B*((k*l)^2+2*n*k)
  refine ⟨2*B,min (n^2) bill,?_,hr,le_min ?_ ?_⟩
  · intro nz
    let : NeZero d := ⟨by omega⟩
    let : NeZero (n*d) := ⟨(Nat.mul_pos (NeZero.pos n) (NeZero.pos d)).ne'⟩
    apply finite (CurvePhasePayoff.label n d) (CurvePhasePayoff.encode n d)
      (CurvePhasePayoff.decode n d) τ (τ/2) hpos hle B k l hB hk hl ht hp
    intro A hA p _ hval hgap
    have rounded := CurvePhasePayoff.report_transfer d A hA p (τ/2) hval hgap
    exact CurveRoundTransfer.good (d:=d) (NeZero.pos d) A hA (τ/2) τ _ rounded hv hg
  · exact_mod_cast min_le_left (n^2) bill
  · exact (Nat.cast_le.mpr (min_le_right (n^2) bill)).trans hq

theorem inverse_log_uniform :
    ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ, (∀ [NeZero n], Available n (1/Real.log n) R Q) ∧
      (R:ℝ) ≤ 4100*Real.log n ∧
      (Q:ℝ) ≤ min ((n:ℝ)^2) (24600*n*(Real.log n)^3) := by
  filter_upwards [uniform,CurvePhysicalUniform.resources] with n alg hn
  have xpos : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hn.1
  have one : 1/Real.log (n:ℝ) ≤ 1 := (div_le_iff₀ xpos).2 (by linarith [hn.1])
  obtain ⟨R,Q,h,hr,hq⟩ := alg _ le_rfl one
  refine ⟨R,Q,h,by simpa using hr,?_⟩
  have hbudget : 24600*(n:ℝ)*Real.log n/(1/Real.log n)^2 = 24600*n*(Real.log n)^3 := by
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    ring
  exact hbudget ▸ hq

#print axioms uniform
#print axioms inverse_log_uniform
end
end Paper01.CurveRationalConfidence
