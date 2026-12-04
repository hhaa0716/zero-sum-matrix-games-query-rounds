import PairExpected
import PairBase
import PairScale

/-! A native expected-query obstruction from the two finite counting
inequalities at a fixed power dimension. The finite labels are the
actual binary boards, including the random choice of terminal bit for value. -/
namespace BinaryReduction.PairEnvelope

open Paper01 Paper01.PairScale Paper01.NearModel PairExpected
noncomputable section

def collision (N B : ℕ) : ℝ := (B:ℝ) * envelope N
def density (N : ℕ) : ℝ :=
  (n N : ℝ) * Real.exp (-(g N : ℝ)/(2*(d N : ℝ)^2))
def heavy (N : ℕ) : ℝ :=
  (g N:ℝ)*(d N:ℝ)/(m N:ℝ)*(20000/99:ℝ)

set_option exponentiation.threshold 10000 in
theorem dim_pos {N : ℕ} (hN : 2 ≤ N) : 0 < n N :=
  Nat.pow_pos (n:=4950) (show 0 < N by omega)

def Certificates (N R B : ℕ) (hN : 2 ≤ N) : Prop :=
  letI : NeZero (n N) := ⟨(dim_pos hN).ne'⟩
  letI : NeZero (d N) := ⟨(parameters hN).1.ne'⟩
  let board := PairBase.board (n:=n N) (d:=d N) 99 (t N) (m N) (g N)
  HardAt .value (1/200) R B (fun z : Bool × PairBase.World (n N) (d N) => board z.1 z.2)
    (1/2 + collision N B + density N) ∧
  HardAt .gap (1/100) R B (board true) (collision N B + density N + heavy N)

theorem transfer {q : ℕ → ℝ} {N R : ℕ} (hN : 2 ≤ N)
    (cert : Certificates N R ⌈12*q (n N)⌉₊ hN)
    (small : collision N ⌈12*q (n N)⌉₊ + density N + heavy N < 1/12) :
    Obstruction .value (1/200) R q ∧ Obstruction .gap (1/100) R q := by
  let : NeZero (n N) := ⟨(dim_pos hN).ne'⟩
  let : NeZero (d N) := ⟨(parameters hN).1.ne'⟩
  let board := PairBase.board (n:=n N) (d:=d N) 99 (t N) (m N) (g N)
  have binary (bit : Bool) (w : PairBase.World (n N) (d N)) :
      Binary (board bit w) := PairBase.binary 99 (t N) (m N) (g N) bit w
  have hmass : 0 ≤ heavy N := by unfold heavy; positivity
  refine ⟨obstruction_of_family (dim_pos hN) .value (1/200) R q _
      (fun z : Bool × PairBase.World (n N) (d N) => board z.1 z.2)
      (fun z => binary z.1 z.2) cert.1 (by linarith),
    obstruction_of_family (dim_pos hN) .gap (1/100) R q _ (board true)
      (binary true) cert.2 (by linarith)⟩

#print axioms transfer
end
end BinaryReduction.PairEnvelope
