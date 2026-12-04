import FrontTwoBatch

/-! A stage of the endpoint algorithm purchases a prescribed list of rows.
Its selected columns may depend on all entries of these rows. A second
batch purchases those columns. The selector can keep its first-stage data
in the middle state; no matrix is passed to it at a different address.
All states, including exhausted queues, obey the bound below. -/
namespace Paper01.GapEndProtocol
open BinaryReduction.FrontTwoBatch Paper01.Adaptive
noncomputable section

structure Kernel (n B m : ℕ) (S M : Type) where
  initial : S
  rows : ℕ → S → Fin B → Fin n
  select : ℕ → S → (Fin B → Fin n → ℚ) → M
  cols : ℕ → M → Fin m → Fin n
  finish : ℕ → M → (Fin n → Fin m → ℚ) → S

variable {n B m : ℕ} [NeZero n] {S M : Type} (K : Kernel n B m S M)

def choose (A : Board n) (r : ℕ) (s : S) : M :=
  K.select r s (fun i j => A (K.rows r s i,j))

def next (A : Board n) (r : ℕ) (s : S) : S :=
  let v := choose K A r s
  K.finish r v (fun i j => A (i,K.cols r v j))

def iterate (A : Board n) : ℕ → S
  | 0 => K.initial
  | r+1 => next K A r (iterate A r)

/-- Reuse the symmetric cached line compiler with a fixed dummy line in
each half. It contributes at most a constant factor (at most one new
row and one new column over the entire run). -/
def policy : Policy n 1 B 0 m S M where
  initial := K.initial
  probes := fun r s _ => ⟨K.rows r s,fun _ => 0,Fin.elim0,Fin.elim0⟩
  middle := fun r s A => choose K A r s
  empirical := fun r v _ => ⟨fun _ => 0,K.cols r v⟩
  advance := fun r v A => K.finish r v (fun i j => A (i,K.cols r v j))

theorem first (A : Board n) (r : ℕ) (s : S) :
    firstView (policy K) A r s = choose K A r s := by
  unfold firstView
  change K.select r s _ = K.select r s _
  congr 1
  funext i j
  exact masked_mem (first_row ((policy K).probes r s) 0 i j)

theorem advance (A : Board n) (r : ℕ) (s : S) :
    advanceState (policy K) A r s = next K A r s := by
  unfold advanceState
  rw [first]
  change K.finish r _ _ = K.finish r _ _
  congr 1
  funext i j
  exact masked_mem (second_col ((policy K).empirical r (choose K A r s)) 0 i j)

theorem states (A : Board n) (H : ℕ) : state (policy K) A H = iterate K A H := by
  induction H with
  | zero => rfl
  | succ r ih => simp only [state,iterate,advance,ih]

abbrev rule := ask (policy K)
abbrev readout (H : ℕ) := decode (policy K) H

theorem actual (A : Board n) (H : ℕ) :
    let tr := run (rule K) (fun _ => A) (2*H)
    tr.length = 2*H ∧ queryCount tr ≤ min (n^2) (H*(2*n*B+2*n*m)) ∧
      readout K H tr = iterate K A H := by
  simpa only [rule,readout,budget,Nat.mul_zero,Nat.add_zero,Nat.mul_one,states] using
    actual_run (policy K) H A

#print axioms actual
end
end Paper01.GapEndProtocol
