import DenseStageAnswer
import InitialRows

/-! Actual batches of the capped §4 algorithm. On an oversize set of marks
the third batch is not issued. All statements concerning the cost hold on
every tape, including failures. Repetitions in different batches are charged. -/
namespace Paper01.Upper.DenseBasicTrace
open Finset DenseStage DenseStageAnswer Paper01.InitialRows
open scoped Classical
noncomputable section

variable {n N k : ℕ}
abbrev Batch (n : ℕ) := Finset (Fin n × Fin n)
def rows (s : Finset (Fin n)) : Batch n := s ×ˢ univ
def cols (s : Finset (Fin n)) : Batch n := univ ×ˢ s
def image {m : ℕ} (w : Fin m → Fin n) := univ.image w

def spent : List (Batch n) → ℕ
  | [] => 0
  | b :: rest => b.card + spent rest

def coverBatch (tape : Tape n N k) (t : ℕ) := cols (image (tape.covered t))
def empiricalBatch (tape : Tape n N k) (t : ℕ) :=
  rows (image (tape.dualRows t)) ∪ cols (image (tape.estimatedCols t))

theorem cover_cost (tape : Tape n N k) (t : ℕ) : (coverBatch tape t).card ≤ n*N := by
  have h : (image (tape.covered t)).card ≤ N := card_image_le.trans (by simp)
  simpa only [coverBatch,cols,card_product,card_univ,Fintype.card_fin] using Nat.mul_le_mul_left n h

theorem empirical_cost (tape : Tape n N k) (t : ℕ) : (empiricalBatch tape t).card ≤ n*(2*(k+1)) := by
  have h (w : Fin (k+1) → Fin n) : (image w).card ≤ k+1 := card_image_le.trans (by simp)
  apply (card_union_le _ _).trans
  simp only [rows,cols,card_product,card_univ,Fintype.card_fin]
  calc
    _ ≤ (k+1)*n+n*(k+1) :=
      Nat.add_le_add (Nat.mul_le_mul_right n (h _)) (Nat.mul_le_mul_left n (h _))
    _ = n*(2*(k+1)) := by ring

/-- The output and the actual address groups are determined in lockstep with
the stage's two short-circuit tests. -/
def instrument (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L K : ℕ) : ℕ → ℕ → Option (Reply n) × List (Batch n)
  | 0,t => (loop A initial tape v δ L K 0 t, [])
  | fuel+1,t =>
    let B := branchRows A initial tape v δ L t
    if (RestrictedSolve.feasible A B v).Nonempty then
      let m := highRows (atStep A initial tape v δ L t) v δ
      if m.card ≤ K then
        let recOut := instrument A initial tape v δ L K fuel (t+1)
        (recOut.1, coverBatch tape t :: empiricalBatch tape t :: rows m :: recOut.2)
      else
        (none, [coverBatch tape t, empiricalBatch tape t])
    else ((RowSelector.rowPick A B v).map Sum.inl, [])

theorem instrument_result (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L K fuel t : ℕ) :
    (instrument A initial tape v δ L K fuel t).1 = loop A initial tape v δ L K fuel t := by
  induction fuel generalizing t with
  | zero => rfl
  | succ fuel ih =>
    simp only [instrument,loop]
    split
    · split
      · exact ih (t+1)
      · rfl
    · rfl

theorem instrument_cost (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L K fuel t : ℕ) :
    let actual := (instrument A initial tape v δ L K fuel t).2
    actual.length ≤ 3*fuel ∧ spent actual ≤ fuel*(n*(N+2*(k+1)+K)) := by
  induction fuel generalizing t with
  | zero => simp [instrument,spent]
  | succ f ih =>
    dsimp only
    rw [instrument]
    split
    · dsimp only
      split
      · rename_i hm
        obtain ⟨hl, hc⟩ := ih (t+1)
        have bound := Nat.mul_le_mul_right n hm
        simp only [spent,List.length_cons,rows,card_product,card_univ,Fintype.card_fin]
        constructor
        · omega
        · rw [Nat.succ_mul f]
          calc
            _ ≤ n*N + (n*(2*(k+1)) + (K*n + f*(n*(N+2*(k+1)+K)))) :=
              Nat.add_le_add (cover_cost tape t) (Nat.add_le_add (empirical_cost tape t) (Nat.add_le_add bound hc))
            _ = _ := by ring
      · simp only [List.length_cons,List.length_nil,spent,Nat.add_zero]
        refine ⟨by omega,?_⟩
        calc
          _ ≤ n*N+n*(2*(k+1)) := Nat.add_le_add (cover_cost tape t) (empirical_cost tape t)
          _ ≤ (f+1)*(n*(N+2*(k+1)+K)) := by
            ring_nf
            omega
    · simp [spent]

def execute (A : Matrix n) {K : ℕ} (w : Fin K → Fin n) (tape : Tape n N k)
    (v δ : ℝ) (L T : ℕ) : Option (Reply n) × List (Batch n) :=
  let B := initialSet K n w
  let r := instrument A B tape v δ L K T 0
  (r.1,rows (readRows K n w) :: r.2)

/-- Counts batches on every tape of the actual capped algorithm, charges
all complete observed lines, and returns precisely the original stage output. -/
theorem execute_spec (A : Matrix n) {K : ℕ} (w : Fin K → Fin n) (tape : Tape n N k)
    (v δ : ℝ) (L T : ℕ) :
    let r := execute A w tape v δ L T
    r.1 = answer A (initialSet K n w) tape v δ L T K ∧
      r.2.length ≤ 1+3*T ∧ spent r.2 ≤ n*(K+T*(N+2*(k+1)+K)) := by
  let B := initialSet K n w
  have h := instrument_cost A B tape v δ L K T 0
  have hb : (readRows K n w).card ≤ K := (initial_card w).trans (min_le_left _ _)
  refine ⟨instrument_result ..,?_,?_⟩
  · change (instrument A B tape v δ L K T 0).2.length + 1 ≤ 1+3*T
    simpa only [Nat.add_comm 1] using Nat.add_le_add_right h.1 1
  · change (rows (readRows K n w)).card + _ ≤ _
    rw [rows,card_product,card_univ,Fintype.card_fin]
    calc
      _ ≤ K*n + T*(n*(N+2*(k+1)+K)) := Nat.add_le_add (Nat.mul_le_mul_right n hb) h.2
      _ = _ := by ring

#print axioms execute_spec
end
end Paper01.Upper.DenseBasicTrace
