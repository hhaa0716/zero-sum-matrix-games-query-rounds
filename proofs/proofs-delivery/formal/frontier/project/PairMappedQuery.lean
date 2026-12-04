import AdaptiveTranscript

/-! An address map may identify different addresses. The delegated transcript
keeps their order and all repeated calls, so the original decision rule can
recover its own addresses using exactly the replies it would have seen. -/
namespace Paper01.PairMappedQuery
open Adaptive
variable {S L A : Type*}

def restore (ask : Rule L A) : Transcript S A → Transcript L A
  | [] => []
  | batch :: past =>
    let old := restore ask past
    (ask past.length old).zip (batch.map Prod.snd) :: old

def translate (f : L → S) (ask : Rule L A) : Rule S A :=
  fun t hist => (ask t (restore ask hist)).map f

private theorem zip_eval (eval : L → A) (qs : List L) :
    qs.zip (qs.map eval) = qs.map (fun q => (q,eval q)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

theorem restore_run (f : L → S) (ask : Rule L A) (oracle : ℕ → S → A) (T : ℕ) :
    restore ask (run (translate f ask) oracle T) =
      run ask (fun t q => oracle t (f q)) T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [run,restore,run_length,translate,ih,List.map_map,Function.comp_def]
    rw [zip_eval]

theorem query_count (f : L → S) (ask : Rule L A) (oracle : ℕ → S → A) (T : ℕ) :
    queryCount (run (translate f ask) oracle T) =
      queryCount (run ask (fun t q => oracle t (f q)) T) := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [queryCount_succ,queryCount_succ,ih]
    simp [translate,restore_run]

#print axioms restore_run
#print axioms query_count
end Paper01.PairMappedQuery
