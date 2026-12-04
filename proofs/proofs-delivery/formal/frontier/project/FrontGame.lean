import FrontEncoding
import FrontWord

/-! Bounded square rational games and their two explicit payoff certificates. -/
namespace Paper01.FrontGame
open FrontEncoding Upper.IntervalSolver
noncomputable section

variable {h l m : ℕ}

def rowTag (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (i : Fin (dimension h l m)) :=
  let p := rowCode h l m i
  if xr p.1 = p.2 then some p.1 else none

def colTag (dig : Fin h → Word l m) (j : Fin (dimension h l m)) :=
  FrontWord.tag (colBlock h l m j) (wordAt h l m j) dig

def board (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (i j : Fin (dimension h l m)) : ℚ :=
  FrontPay.pay bit (rowTag xr i) (colTag dig j)

theorem board_pay (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (i j : Fin (dimension h l m)) :
    board bit xr dig i j = FrontPay.pay bit (rowTag xr i) (colTag dig j) := rfl

theorem row_representative (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (r : FrontPay.RowLabel h l) : rowTag xr (rowIndex r (xr r)) = some r := by
  simp [rowTag]

theorem rowTag_eq_iff (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (i : Fin (dimension h l m)) (r : FrontPay.RowLabel h l) :
    rowTag xr i = some r ↔ i = rowIndex r (xr r) := by
  constructor
  · intro htag
    unfold rowTag at htag
    dsimp only at htag
    split at htag
    next e =>
      have he := Option.some.inj htag
      subst r
      apply (rowEquiv h l m).injective
      change rowCode h l m i = rowCode h l m _
      rw [rowCode_rowIndex]
      exact Prod.ext rfl e.symm
    next => contradiction
  · rintro rfl
    exact row_representative _ _

theorem terminal_representative (dig : Fin h → Word l m) (p : Fin h) :
    colTag dig (colIndex p (dig p)) = some (p,none) := by
  apply (FrontWord.tag_terminal_iff _ _ _ _).2
  exact ⟨by simp, fun j => by simp⟩

theorem unit (hh : 0<h) (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (i j : Fin (dimension h l m)) :
    board bit xr dig i j ∈ Set.Icc (0:ℚ) 1 :=
  FrontPay.unit hh bit (rowTag xr i) (colTag dig j)

theorem separation (hh : 0<h) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) :
    gameValue (fun i j => (board false xr dig i j : ℝ)) + 1/(2*(h:ℝ)*FrontPay.count h l) ≤
      gameValue (fun i j => (board true xr dig i j : ℝ)) :=
  FrontPay.value_separation hh (rowTag xr) (colTag dig) (fun r => rowIndex r (xr r))
    (fun p => colIndex p (dig p)) (row_representative xr) (terminal_representative dig)

end
end Paper01.FrontGame
