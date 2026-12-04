import TightBatchMachine
import FrontBitPay
import PairPadGame

/-! A rational entry is the average of one replica-row in its binary block.
All of its addresses can be issued in the same batch, including after the
original construction is padded to the public ambient dimension. -/
namespace Paper01.TightBinaryReader
open Adaptive PathCollision ValueQueryModel TightBatchMachine
noncomputable section
variable {n d N : ℕ} [NeZero d]

def probe (fit : n*d ≤ N) (q : Cell n) (b : Fin d) : Cell N :=
  ((FrontBitPay.idx q.1 (0:Fin d)).castLE fit, (FrontBitPay.idx q.2 b).castLE fit)

def encoding (fit : n*d ≤ N) : Encoding (Cell n) ℚ (Cell N) ℚ where
  probes q := List.ofFn (probe fit q)
  read B q := (∑ b : Fin d, B (probe fit q b)) / d
  local_read A B q h := by
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    exact h _ (List.mem_ofFn.mpr ⟨b,rfl⟩)

@[simp] theorem width (fit : n*d ≤ N) (q : Cell n) :
    ((encoding fit).probes q).length = d := by simp [encoding]

variable [NeZero (n*d)]

omit [NeZero d] in
private theorem project_cast (fit : n*d ≤ N) (j : Fin (n*d)) :
    PairPadGame.project fit (j.castLE fit) = j := by
  simp [PairPadGame.project, j.isLt]

theorem read_eq (fit : n*d ≤ N) {A : MatrixInput n} {B : MatrixInput (n*d)}
    (reg : FrontBitPay.Regular A B) :
    (encoding fit).read (fun p => PairPadGame.pad fit B p.1 p.2) =
    (fun q => A q.1 q.2) := by
  funext q
  change (∑ b : Fin d, PairPadGame.pad fit B (probe fit q b).1 (probe fit q b).2) / d = _
  simp only [probe, PairPadGame.pad, project_cast, reg.row_sum]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne d)

theorem simulate {S : Type*} (M : Machine (Cell n) ℚ S) (fit : n*d ≤ N)
    {A : MatrixInput n} {B : MatrixInput (n*d)} (reg : FrontBitPay.Regular A B)
    (s0 : S) (t : ℕ) :
    let Q := lift M (encoding fit)
    let host := fun p : Cell N => PairPadGame.pad fit B p.1 p.2
    let tr := run (ask Q s0) (fun _ => host) t
    decode Q s0 tr = iterate M s0 (fun q => A q.1 q.2) t ∧
    queryCount tr = d * queryCount
      (run (ask M s0) (fun _ q => A q.1 q.2) t) := by
  dsimp only
  constructor
  · rw [replay, lift_iterate, read_eq fit reg]
  · rw [lift_paid M (encoding fit) d (width fit), read_eq fit reg]

#print axioms read_eq
#print axioms simulate
end
end Paper01.TightBinaryReader
