import FrontHistPolicy
import DiagTrialEnd

/-! A successful draw in one actual trial certifies the exclusion condition
    used by the deterministic history argument. -/
namespace Paper01.DiagPolicyRound

open BinaryReduction.FrontTwoBatch Upper Upper.IntervalSolver Upper.ZeroError
open FrontHistPolicy FrontHistory FrontHistLocal FrontTwoRate FrontCenterSampling
open FrontProbeRandom DiagTrialEnd
noncomputable section

variable {n d l k : ℕ} [NeZero n]

theorem excludes (P : Params d k) (A : Board n) (a v : ℝ) (h : Hist n) (t : ℕ)
    (p : Probe n d l) (u : Emp n k) (ha : 0<a) (ha1 : a≤1/4) (he : 0<P.e)
    (hbs : P.bs = small a P.e) (hbl : P.bl = large a P.e)
    (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1)
    (cover : CoverOK (mat A) (smoothMix (Xcenter h t (v+P.e)))
      (smoothMix (Ycenter h t (v-P.e))) ((2:ℝ)^(clippingExponent n a))
      ((2:ℝ)^(clippingExponent n (1/4))) (P.e/16) p)
    (emp : EmpOK (mat A) (strategies p (surrogate p A) P.bs P.bl P.hsmall P.hs P.hl).1
      (strategies p (surrogate p A) P.bs P.bl P.hsmall P.hs P.hl).2 (P.e/16) u) :
    Excludes (mat A) a P.e v h t (empiricalMix P.hemp u.rows) (empiricalMix P.hemp u.cols) := by
  let w := saddle p (surrogate p A) P.bs P.bl P.hsmall P.hs P.hl
  refine excludes_of_round (mat A) (surrogate p A) a P.e v h t ha ha1 he
    (Set.range p.smallRows) (Set.range p.largeRows) (Set.range p.smallCols) (Set.range p.largeCols)
    w.x w.y w.w _ _ unit (FrontLocalGame.masked_range unit _ _ _ _)
    (FrontLocalGame.masked_agrees (mat A) _ _ _ _) ?_ ?_ ?_ ?_ ?_ ?_
    cover.1 cover.2.2.1 cover.2.1 cover.2.2.2
  · simpa only [←hbs,←hbl] using w.hx
  · simpa only [←hbs,←hbl] using w.hy
  · simpa only [←hbs,←hbl] using w.rowUpper
  · simpa only [←hbs,←hbl] using w.colLower
  · exact FrontStageRandom.empirical_mean_bound _ _ P.hemp u.rows emp.1
  · exact FrontStageRandom.empirical_mean_bound _ _ P.hemp u.cols emp.2

end
end Paper01.DiagPolicyRound
