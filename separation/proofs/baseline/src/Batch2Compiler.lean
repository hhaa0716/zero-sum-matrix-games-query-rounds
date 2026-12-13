import FrontTwoBatch
import GridFirst

/-! Compilation of deterministic post-tape proposal machines. The transition
sees only its requested lines. A speculative half-step may process up to B
draws, closing the block earlier makes no change to the pathwise cap. -/
namespace Batch2
open BinaryReduction.FrontTwoBatch Paper01.Adaptive Paper01.FirstReadNormalForm
noncomputable section
variable {n B : ℕ} {S M O : Type}

abbrev Line (n : ℕ) := Fin n → ℚ
abbrev Lines (n b : ℕ) := Fin b → Line n

structure Machine (n B : ℕ) (S M O : Type) where
  initial : S
  propose : ℕ → S → (Fin (2*B) → Fin n) × (Fin (2*B) → Fin n)
  play : ℕ → S → Lines n (2*B) → Lines n (2*B) → M
  deferred : ℕ → M → (Fin B → Fin n) × (Fin B → Fin n)
  reveal : ℕ → M → Lines n B → Lines n B → S
  decode : S → O

namespace Machine
variable (C : Machine n B S M O)

def policy : Policy n 1 (2*B) 0 B S M where
  initial := C.initial
  probes t s _ := ⟨(C.propose t s).1,(C.propose t s).2,Fin.elim0,Fin.elim0⟩
  middle t s A := C.play t s (fun l j => A ((C.propose t s).1 l,j))
    (fun l i => A (i,(C.propose t s).2 l))
  empirical t m _ := ⟨(C.deferred t m).1,(C.deferred t m).2⟩
  advance t m A := C.reveal t m (fun l j => A ((C.deferred t m).1 l,j))
    (fun l i => A (i,(C.deferred t m).2 l))

def middle (A : Board n) (t : ℕ) (s : S) :=
  C.play t s (fun l j => A ((C.propose t s).1 l,j))
    (fun l i => A (i,(C.propose t s).2 l))

def execute (A : Board n) : ℕ → S
  | 0 => C.initial
  | t+1 =>
    let m := C.middle A t (execute A t)
    C.reveal t m (fun l j => A ((C.deferred t m).1 l,j))
      (fun l i => A (i,(C.deferred t m).2 l))

theorem mid_exact (A : Board n) (t : ℕ) (s : S) :
    firstView C.policy A t s = C.middle A t s := by
  unfold firstView
  let U := firstCells (C.policy.probes t s)
  have row (l : Fin (2*B)) (j : Fin n) : ((C.propose t s).1 l,j) ∈ U :=
    first_row (C.policy.probes t s) 0 l j
  have col (l : Fin (2*B)) (i : Fin n) : (i,(C.propose t s).2 l) ∈ U :=
    first_col (C.policy.probes t s) 0 i l
  change C.play t s (fun l j => masked U A ((C.propose t s).1 l,j))
    (fun l i => masked U A (i,(C.propose t s).2 l)) = C.middle A t s
  simp only [middle,fun l j => masked_mem (A:=A) (row l j),fun l i => masked_mem (A:=A) (col l i)]

theorem execution (A : Board n) (t : ℕ) : state C.policy A t = C.execute A t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state,ih,advanceState,mid_exact,execute]
    let m := C.middle A t (C.execute A t)
    let U := secondCells (C.policy.empirical t m)
    have row (l : Fin B) (j : Fin n) : ((C.deferred t m).1 l,j) ∈ U :=
      second_row (C.policy.empirical t m) 0 l j
    have col (l : Fin B) (i : Fin n) : (i,(C.deferred t m).2 l) ∈ U :=
      second_col (C.policy.empirical t m) 0 i l
    change C.reveal t m (fun l j => masked U A ((C.deferred t m).1 l,j))
      (fun l i => masked U A (i,(C.deferred t m).2 l)) = C.reveal t m
        (fun l j => A ((C.deferred t m).1 l,j)) (fun l i => A (i,(C.deferred t m).2 l))
    simp only [fun l j => masked_mem (A:=A) (row l j),fun l i => masked_mem (A:=A) (col l i)]

def rule := ask C.policy
def read (blocks : ℕ) (tr : Transcript (Cell n) ℚ) :=
  C.decode (BinaryReduction.FrontTwoBatch.decode C.policy blocks tr)
def result (blocks : ℕ) (A : Board n) := C.decode (C.execute A blocks)

theorem compile (m : ℕ) (A : Board n) :
    let tr := run C.rule (fun _ => A) (2*m)
    tr.length = 2*m ∧ (addresses tr).card = queryCount tr ∧
      queryCount tr ≤ min (n^2) (6*n*B*m) ∧ C.read m tr = C.result m A := by
  obtain ⟨len,bnd,e⟩ := actual_run C.policy m A
  refine ⟨len,Unified.distinct (causal C.policy m) A trivial,?_,?_⟩
  · apply bnd.trans_eq
    unfold budget
    congr 1
    ring
  · unfold read result rule
    rw [e,execution]

#print axioms execution
#print axioms compile
end Machine
end
end Batch2

