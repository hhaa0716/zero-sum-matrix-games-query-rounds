import FrontGame
import FrontierPaySearch

/-! The exact search-success predicate forces mass on a single hidden address. -/
namespace Paper01.FrontGame
open FrontEncoding HiddenPath.Search Upper
noncomputable section

theorem strong_gap_mass {h l m : ℕ} [NeZero (dimension h l m)] (hh : 0<h)
    (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m)
    (s : ℝ) (x y : Mixed (Fin (dimension h l m)))
    (good : NearModel.Good (board true xr dig) s .gap (x,y)) :
    1/(FrontPay.count h l : ℝ) - 2*h*s ≤
      x.weight (rowIndex (.inl (Fin.last h)) (xr (.inl (Fin.last h)))) :=
  FrontPay.strategy_mass hh (rowTag xr) (colTag dig) (fun r => rowIndex r (xr r))
    (fun p => colIndex p (dig p)) (row_representative xr) (terminal_representative dig)
    _ (fun i => rowTag_eq_iff xr i (.inl (Fin.last h)))
    (OutputMatch.upperModelStrategy x) (OutputMatch.upperModelStrategy y) s good

end
end Paper01.FrontGame
