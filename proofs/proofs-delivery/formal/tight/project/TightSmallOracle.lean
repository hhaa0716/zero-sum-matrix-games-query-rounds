import TightNativeProbe
import TightTerminalRead

/-! Exact hidden-bit recovery for the publicly parametrized oracle, reading
only the entries of a list of ordinary columns selected from past answers. -/
namespace Paper01.TightSmallOracle
open Adaptive FrontEncoding TightNativeProbe
noncomputable section
open scoped Classical
variable {h l m d N : ℕ} [NeZero m]

def lastReply (tr : Transcript (Word l m) (Fin (Size h l m d) → ℚ)) : Bool :=
  match tr.head?.bind List.head? with
    | some (_,c) => bitReply c
    | none => false

def rule (e : Fin (Size h l m d) → Fin N) (p : Fin h) (b : Fin d) (k R : ℕ) :
    Rule (Fin N × Fin N) ℚ :=
  TightLineRule.rule (address e p b) (TightTerminalRead.rule k R (onLine p))

def report (e : Fin (Size h l m d) → Fin N) (p : Fin h) (b : Fin d) (k R : ℕ)
    (tr : Transcript (Fin N × Fin N) ℚ) : Bool :=
  lastReply (TightLineRule.unpack (address e p b) (TightTerminalRead.rule k R (onLine p)) tr)

theorem correct (hd : 0<d) (e : Fin (Size h l m d) → Fin N) (p : Fin h)
    (hp : p.val+1=h) (b : Fin d) (k R : ℕ) (enough : l+1 ≤ R*k)
    (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (A : ValueQueryModel.MatrixInput N)
    (reg : FrontBitPay.Regular (FrontGame.board bit xr dig) (fun i j => A (e i) (e j))) :
    let tr := run (rule e p b k R) (fun _ q => A q.1 q.2) (R+1)
    report e p b k R tr = bit ∧ queryCount tr = Size h l m d * (R*m^k+1) := by
  dsimp only
  let oracle (_t : ℕ) (q : Fin N × Fin N) := A q.1 q.2
  let addr := address e p b
  let test := onLine (l:=l) (m:=m) (d:=d) p
  let virtual := TightTerminalRead.rule k R test
  let get := read addr A
  have act : ∀ t w, test t w (get w) ↔ TightPrefixSearch.Agrees t w (dig p) :=
    test_correct hd e p b bit xr dig A reg
  have fin := TightTerminalRead.result k R enough test get (dig p) act
  constructor
  · change lastReply (TightLineRule.unpack addr virtual
      (run (TightLineRule.rule addr virtual) oracle (R+1))) = bit
    rw [TightLineRule.trace]
    change lastReply (run virtual (fun _ => get) (R+1)) = bit
    unfold lastReply
    rw [fin]
    exact bit_correct hd e p hp b bit xr dig A reg
  · change queryCount (run (TightLineRule.rule addr virtual) oracle (R+1)) = _
    rw [TightLineRule.count]
    simp [virtual,TightTerminalRead.cost]

#print axioms correct
end
end Paper01.TightSmallOracle
