import AdaptiveTranscript

/-! Realization of a deterministic, answer-driven controller in the paper's
original entry-query model. The internal state, next-address list and decoder
are fixed before the input. The transition is given only answers in its batch. -/
namespace RankCheck.OriginalBatch

open Paper01.Adaptive

structure Controller (Cell Answer State Output : Type*) where
  initial : State
  addresses : State → List Cell
  advance : State → List (Cell × Answer) → State
  decode : State → Output

variable {Cell Answer State Output : Type*} (M : Controller Cell Answer State Output)

def replay : Transcript Cell Answer → State
  | [] => M.initial
  | batch :: past => M.advance (replay past) batch

def rule : Rule Cell Answer := fun _ history => M.addresses (replay M history)

def decoder (tr : Transcript Cell Answer) : Output := M.decode (replay M tr)

/-- A direct run of the same finite controller on a fixed, static input. -/
def state (A : Cell → Answer) : ℕ → State
  | 0 => M.initial
  | k+1 =>
    let s := state A k
    M.advance s ((M.addresses s).map fun c => (c,A c))

def work (A : Cell → Answer) : ℕ → ℕ
  | 0 => 0
  | k+1 => work A k + (M.addresses (state M A k)).length

theorem replay_run (A : Cell → Answer) (k : ℕ) :
    replay M (run (rule M) (fun _ => A) k) = state M A k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, replay, rule, ih, state]

theorem queryCount_run (A : Cell → Answer) (k : ℕ) :
    queryCount (run (rule M) (fun _ => A) k) = work M A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [queryCount_succ, ih]
    simp only [rule, replay_run, work, Nat.add_comm]

theorem decoder_run (A : Cell → Answer) (k : ℕ) :
    decoder M (run (rule M) (fun _ => A) k) = M.decode (state M A k) := by
  simp only [decoder, replay_run]

/-- For example, a controller which reasons about real payoffs may receive
the exact rational answers originally charged to the query budget. -/
def convertAnswers {Source : Type*} (f : Source → Answer) :
    Controller Cell Source State Output where
  initial := M.initial
  addresses := M.addresses
  advance s batch := M.advance s (batch.map fun v => (v.1, f v.2))
  decode := M.decode

theorem convert_state {Source : Type*} (f : Source → Answer) (A : Cell → Source) (k : ℕ) :
    state (convertAnswers M f) A k = state M (f ∘ A) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [state]
    rw [ih]
    simp only [convertAnswers, List.map_map, Function.comp_def]

theorem convert_work {Source : Type*} (f : Source → Answer) (A : Cell → Source) (k : ℕ) :
    work (convertAnswers M f) A k = work M (f ∘ A) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [work]
    rw [ih, convert_state]
    rfl

end RankCheck.OriginalBatch
