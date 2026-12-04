import TightPrefixRead
import TightPrefixSearch

/-! Connecting the line predicates to the actual expanded binary board. A
public map of its row and column indices also permits padding the board.
The predicates are defined on a single returned vector of bits. -/
namespace Paper01.TightNativeProbe
open FrontEncoding TightPrefixRead
noncomputable section
open scoped Classical
variable {h l m d N : ℕ}

abbrev Size (h l m d : ℕ) := dimension h l m * d

def address (e : Fin (Size h l m d) → Fin N) (p : Fin h) (b : Fin d)
    (w : Word l m) (i : Fin (Size h l m d)) : Fin N × Fin N :=
  (e i,e (FrontBitPay.idx (colIndex p w) b))

def onLine (p : Fin h) (t : ℕ) (_ : Word l m) (c : Fin (Size h l m d) → ℚ) : Prop :=
  t=0 ∨ prefixHit p t (decoded c)

def bitReply (c : Fin (Size h l m d) → ℚ) : Bool :=
  decide (strong (h:=h) (l:=l) (m:=m) (decoded c))

def read {X : Type*} (addr : Word l m → X → Fin N × Fin N)
    (A : ValueQueryModel.MatrixInput N) (w : Word l m) (i : X) : ℚ :=
  A (addr w i).1 (addr w i).2

theorem public_col (hd : 0<d) (e : Fin (Size h l m d) → Fin N) (p : Fin h) (b : Fin d)
    (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (A : ValueQueryModel.MatrixInput N)
    (reg : FrontBitPay.Regular (FrontGame.board bit xr dig) (fun i j => A (e i) (e j)))
    (w : Word l m) :
    decoded (read (address e p b) A w) = observed bit xr dig p w :=
  decoded_eq hd reg _ b

theorem test_correct (hd : 0<d) (e : Fin (Size h l m d) → Fin N) (p : Fin h) (b : Fin d)
    (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (A : ValueQueryModel.MatrixInput N)
    (reg : FrontBitPay.Regular (FrontGame.board bit xr dig) (fun i j => A (e i) (e j)))
    (t : ℕ) (w : Word l m) :
    onLine p t w (read (address e p b) A w) ↔ TightPrefixSearch.Agrees t w (dig p) := by
  by_cases ht : t=0
  · simp [ht,onLine,TightPrefixSearch.Agrees]
  · rw [onLine, public_col hd e p b bit xr dig A reg]
    simp only [ht,false_or,TightPrefixSearch.Agrees]
    exact prefix_iff bit xr dig p w (Nat.pos_of_ne_zero ht)

theorem bit_correct (hd : 0<d) (e : Fin (Size h l m d) → Fin N) (p : Fin h)
    (hp : p.val+1=h) (b : Fin d) (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (A : ValueQueryModel.MatrixInput N)
    (reg : FrontBitPay.Regular (FrontGame.board bit xr dig) (fun i j => A (e i) (e j))) :
    bitReply (read (address e p b) A (dig p)) = bit := by
  rw [bitReply,public_col hd e p b bit xr dig A reg]
  cases bit <;> simp [terminal_iff _ _ _ _ hp]

#print axioms test_correct
#print axioms bit_correct
end
end Paper01.TightNativeProbe
