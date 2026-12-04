import TightFamilySparseRun
import TightBinaryReader
import FrontBitRegular

/-! The large-radix protocol on the padded, binary, scalar-entry oracle.
The finite protocol is fixed by the public parameters. Each path pays
for every probe used in decoding a rational entry. -/
namespace Paper01.TightFamilyLargeRun
open FrontEncoding FrontGame TightFamilySparseRun TightBatchMachine Adaptive
open ValueQueryModel PathCollision
noncomputable section
variable {h l m N : ℕ}
variable [NeZero (2*h)] [NeZero (dimension h l m*(2*h))]

abbrev rounds (h l : ℕ) := 2*FrontPay.count h l+1

abbrev queryMachine (fit : dimension h l m*(2*h) ≤ N) :=
  lift (detector h l m) (TightBinaryReader.encoding fit)

abbrev queryRule (fit : dimension h l m*(2*h) ≤ N) :=
  ask (queryMachine fit) (start h l m)

def output (fit : dimension h l m*(2*h) ≤ N) (tr : Transcript (Cell N) ℚ) : Bool :=
  match decode (queryMachine fit) (start h l m) tr with
  | .done verdict => !verdict
  | _ => false

def host (fit : dimension h l m*(2*h) ≤ N) (b : Bool)
    (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) : MatrixInput N :=
  PairPadGame.pad fit (FrontBitBlocks.matrix (2*h) (board b xr dig))

theorem correct (hh : 0<h) (fit : dimension h l m*(2*h) ≤ N) (b : Bool)
    (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) :
    let tr := run (queryRule fit) (fun _ p => host fit b xr dig p.1 p.2) (rounds h l)
    output fit tr = b ∧ queryCount tr ≤ (rounds h l) * N * (h+1) := by
  let A := board b xr dig
  let d := 2*h
  have reg : FrontBitPay.Regular A (FrontBitBlocks.matrix d A) := by
    apply FrontBitBlocks.regular
    intro i j
    exact FrontBitBlocks.grid hh b _ _
  have sim := TightBinaryReader.simulate (detector h l m) fit reg (start h l m) (rounds h l)
  have state := sim.1.trans (machine_verdict hh b xr dig)
  dsimp only
  refine ⟨?_, sim.2.trans_le ?_⟩
  · unfold output
    change (match decode (queryMachine fit) (start h l m) _ with
      | .done verdict => !verdict
      | _ => false) = b
    rw [show decode (queryMachine fit) (start h l m)
      (run (queryRule fit) (fun _ p => host fit b xr dig p.1 p.2) (rounds h l))
       = .done (!b) from state]
    exact Bool.not_not _
  · have paid := cost_le (detector h l m) (start h l m) (fun q => A q.1 q.2)
        (rounds h l) (dimension h l m*(h+1)) (fun _ _ => machine_width _)
    calc
      _ ≤ d*((rounds h l)*(dimension h l m*(h+1))) := Nat.mul_le_mul_left d paid
      _ = (rounds h l)*(dimension h l m*d)*(h+1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right (h+1) (Nat.mul_le_mul_left (rounds h l) fit)

#print axioms correct
end
end Paper01.TightFamilyLargeRun
