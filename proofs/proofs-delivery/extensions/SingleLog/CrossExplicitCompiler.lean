import CrossOracleCompiler

/-! Execute an all-input causal schedule using a specified default entry.
The estimator sees only the received transcript. To decide the next batch it
fills unread cells with the default, replays the plan on this explicit board,
and removes all cells from previously planned batches. Causality proves this
computes the same requests as the omniscient trajectory. -/
namespace BinaryReduction.CrossExplicitCompiler

open Finset Paper01.Adaptive
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open BinaryReduction.CrossOracleCompiler (plan seen_plan)

variable {Cell Entry Result : Type} [DecidableEq Cell]

/-- Apply recorded answers to a board. No entry outside the list is altered. -/
def overlay : List (Cell × Entry) → (Cell → Entry) → (Cell → Entry)
  | [], old => old
  | (p,v) :: rest, old => fun q => if q = p then v else overlay rest old q

/-- Newer batches overwrite older ones. On an actual oracle all answers for
an address coincide, irrespective of the order of stored answers. -/
def complete (defaultEntry : Entry) : Transcript Cell Entry → (Cell → Entry)
  | [] => fun _ => defaultEntry
  | batch :: prior => overlay batch (complete defaultEntry prior)

private theorem overlay_answers (cells : List Cell) (A old : Cell → Entry) (q : Cell) :
    overlay (cells.map (fun p => (p,A p))) old q =
      if q ∈ cells then A q else old q := by
  induction cells with
  | nil => simp [overlay]
  | cons p ps ih =>
    by_cases h : q = p
    · subst q
      simp [overlay]
    · simp [overlay, h, ih]

private theorem complete_seen (d : Entry) (P : Plan Cell Entry) (A : Cell → Entry)
    (t : ℕ) (q : Cell) (hq : q ∈ seen P A t) :
    complete d (rounds P A t) q = A q := by
  induction t with
  | zero => simp [seen] at hq
  | succ t ih =>
    rw [rounds, complete, overlay_answers]
    rcases mem_union.mp hq with h | h
    · split <;> first | rfl | exact ih h
    · exact if_pos (List.mem_toFinset.mp h)

private theorem complete_agree (d : Entry) (P : Plan Cell Entry) (A : Cell → Entry)
    (t : ℕ) : agree P A (complete d (rounds P A t)) t :=
  (agree_iff ..).2 (fun q hq => (complete_seen d P A t q hq).symm)

noncomputable def raw (d : Entry) (cells : (Cell → Entry) → ℕ → Finset Cell) :
    Rule Cell Entry :=
  fun t h => cached (plan cells) (complete d h) t

noncomputable def rule (d : Entry) (cells : (Cell → Entry) → ℕ → Finset Cell)
    (Q : ℕ) : Rule Cell Entry := Paper01.Adaptive.capped (raw d cells) Q

def read (d : Entry) (answer : (Cell → Entry) → Result) :
    Transcript Cell Entry → Result := fun h => answer (complete d h)

private theorem raw_trace {cells : (Cell → Entry) → ℕ → Finset Cell}
    {answer : (Cell → Entry) → Result} {T : ℕ}
    (caus : Causal (fun _ => True) (plan cells) answer T) (d : Entry)
    (A : Cell → Entry) {t : ℕ} (ht : t ≤ T) :
    run (raw d cells) (fun _ => A) t = rounds (cached (plan cells)) A t := by
  let P := cached (plan cells)
  have hc : Causal (fun _ => True) P answer T := cached_causal caus
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, rounds, ih (by omega)]
    have hs := hc.next A _ trivial trivial t (by omega) (complete_agree d P A t)
    change (P (complete d (rounds P A t)) t).map _ :: _ = (P A t).map _ :: _
    rw [← hs]

/-- Explicit fixed rule and readout, with uniform cost, fixed batch horizon,
and pointwise fidelity on every affordable ideal trajectory. -/
theorem explicit_run {cells : (Cell → Entry) → ℕ → Finset Cell}
    {answer : (Cell → Entry) → Result} {T : ℕ}
    (caus : Causal (fun _ => True) (plan cells) answer T) (d : Entry) (Q : ℕ)
    (A : Cell → Entry) :
    let tr := run (rule d cells Q) (fun _ => A) T
    tr.length = T ∧ queryCount tr ≤ Q ∧
    (((range T).biUnion (cells A)).card ≤ Q → read d answer tr = answer A) := by
  let P := cached (plan cells)
  have hc : Causal (fun _ => True) P answer T := cached_causal caus
  have hr := raw_trace caus d A (le_refl T)
  have hsim := compiled_rounds hc A trivial (le_refl T)
  have cost : queryCount (run (raw d cells) (fun _ => A) T) =
      ((range T).biUnion (cells A)).card := by
    rw [hr, ← hsim, compiled_cost hc A trivial]
    exact (cached_count (plan cells) A T).trans (congrArg Finset.card (seen_plan cells A T))
  refine ⟨run_length .., capped_budget .., ?_⟩
  intro afford
  rw [rule, capped_run_eq_when_affordable _ _ _ _ (cost.le.trans afford), hr]
  exact (hc.final A _ trivial trivial (complete_agree d P A T)).symm

#print axioms explicit_run
end BinaryReduction.CrossExplicitCompiler
