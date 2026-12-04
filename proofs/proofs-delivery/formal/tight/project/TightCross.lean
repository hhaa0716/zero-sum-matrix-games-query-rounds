import FrontTwoBatch

/-! Exact two-batch physical implementation of a block of offline moves.
Only entries at proposed row/column pairs are accessible to the block
selector. The committed actions are then scanned as complete rows/columns.
On every tape, including a failed simulation, the compiler returns the
same terminal state as the specified recurrence and pays the stated cap. -/
namespace Paper01.TightCross
open BinaryReduction.FrontTwoBatch Paper01.Adaptive
noncomputable section

structure Kernel (n l k : ℕ) (S W : Type) where
  initial : S
  candidates : ℕ → S → Emp n l
  select : ℕ → S → (Fin l → Fin l → ℚ) → W
  chosen : ℕ → S → W → Emp n k
  update : ℕ → S → W → (Fin k → Fin n → ℚ) → (Fin n → Fin k → ℚ) → S

variable {n l k : ℕ} {S W : Type} (K : Kernel n l k S W)

def rect (A : Board n) (p : Emp n l) (i j : Fin l) : ℚ := A (p.rows i, p.cols j)

def rowLines (A : Board n) (p : Emp n k) (i : Fin k) (j : Fin n) : ℚ := A (p.rows i,j)

def colLines (A : Board n) (p : Emp n k) (i : Fin n) (j : Fin k) : ℚ := A (i,p.cols j)

def decision (A : Board n) (t : ℕ) (s : S) := K.select t s (rect A (K.candidates t s))

def next (A : Board n) (t : ℕ) (s : S) : S :=
  let w := decision K A t s
  let p := K.chosen t s w
  K.update t s w (rowLines A p) (colLines A p)

def states (A : Board n) : ℕ → S
  | 0 => K.initial
  | t+1 => next K A t (states A t)

def singleProbe (p : Emp n l) : Probe n 0 l :=
  ⟨Fin.elim0, Fin.elim0, p.rows, p.cols⟩

def policy : Policy n 1 0 l k S (S × W) where
  initial := K.initial
  probes := fun t s _ => singleProbe (K.candidates t s)
  middle := fun t s A => (s,decision K A t s)
  empirical := fun t m _ => K.chosen t m.1 m.2
  advance := fun t m A =>
    K.update t m.1 m.2 (rowLines A (K.chosen t m.1 m.2)) (colLines A (K.chosen t m.1 m.2))

theorem first_eq (A : Board n) (t : ℕ) (s : S) :
    firstView (policy K) A t s = (s,decision K A t s) := by
  unfold firstView
  change (_,K.select t s (rect (masked _ A) _)) = (_,K.select t s (rect A _))
  congr 2
  funext i j
  exact masked_mem (first_rect ((policy K).probes t s) 0 i j)

theorem next_eq (A : Board n) (t : ℕ) (s : S) :
    advanceState (policy K) A t s = next K A t s := by
  unfold advanceState
  rw [first_eq]
  dsimp only [policy, next]
  congr 1
  · funext i j
    exact masked_mem (second_row (fun (_ : Fin 1) => K.chosen t s (decision K A t s)) 0 i j)
  · funext i j
    exact masked_mem (second_col (fun (_ : Fin 1) => K.chosen t s (decision K A t s)) 0 i j)

theorem state_eq (A : Board n) (B : ℕ) : state (policy K) A B = states K A B := by
  induction B with
  | zero => rfl
  | succ b ih => simp only [state, states, next_eq, ih]

abbrev rule := ask (policy K)

abbrev readout (B : ℕ) := decode (policy K) B

theorem actual (A : Board n) (B : ℕ) :
    let tr := run (rule K) (fun _ => A) (2*B)
    tr.length = 2*B ∧ queryCount tr ≤ min (n^2) (B*(l*l+2*n*k)) ∧
      readout K B tr = states K A B := by
  simpa only [rule,readout,budget,Nat.mul_zero,Nat.zero_add,Nat.mul_one,
    state_eq] using actual_run (policy K) B A

#print axioms actual
end
end Paper01.TightCross
