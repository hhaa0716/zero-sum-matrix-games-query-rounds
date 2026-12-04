import CurveRationalFinite
import CurvePhasePayoff
import CurveRoundTransfer
import CurvePhysicalCost

/-! The inverse-log endpoint for every bounded rational input, in the
physical entry-query model. There is one rule, decoder and random law
per dimension. The two precision requirements hold on the same event. -/
namespace Paper01.CurveRational
open Filter BinaryReduction.WholeWindow
noncomputable section

abbrev ExistsRun (n : ℕ) (s : ℝ) (R Q : ℕ) : Prop :=
  ∀ [NeZero n], Available n s R Q

theorem inverse_log :
    ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ, ExistsRun n (1/Real.log n) R Q ∧
      (R:ℝ) ≤ 8200*Real.log n ∧
      (Q:ℝ) ≤ min ((n:ℝ)^2) (98400*n*(Real.log n)^3) := by
  filter_upwards [CurvePhysicalCost.resources] with n hn
  obtain ⟨hx,hτ,hτ1,B,k,l,hB,hk,hl,ht,hp,hr,hq⟩ := hn
  let d := CurveLiftTolerance.phases n
  let τ := CurvePhysicalCost.accuracy n
  obtain ⟨hd,_,hv,hg⟩ := CurveLiftTolerance.budget hx
  let bill := B*((k*l)^2+2*n*k)
  refine ⟨2*B,min (n^2) bill,?_,hr,le_min ?_ ?_⟩
  · intro nz
    let : NeZero d := ⟨by change CurveLiftTolerance.phases n ≠ 0; omega⟩
    let : NeZero (n*d) := ⟨(Nat.mul_pos (NeZero.pos n) (NeZero.pos d)).ne'⟩
    apply finite (CurvePhasePayoff.label n d) (CurvePhasePayoff.encode n d)
      (CurvePhasePayoff.decode n d) (1/Real.log n) τ hτ hτ1
      B k l hB hk hl ht hp
    intro A hA p _ hval hgap
    have rounded := CurvePhasePayoff.report_transfer d A hA p τ hval hgap
    apply CurveRoundTransfer.good (d:=d) (NeZero.pos d) A hA τ _ _ rounded _ hg
    calc
      _ ≤ 1/(2*Real.log (n:ℝ)) := hv
      _ = (1/Real.log (n:ℝ))/2 := by ring
  · exact_mod_cast min_le_left (n^2) bill
  · exact (Nat.cast_le.mpr (min_le_right (n^2) bill)).trans hq

#print axioms inverse_log
end
end Paper01.CurveRational
