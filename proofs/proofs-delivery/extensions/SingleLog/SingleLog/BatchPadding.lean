import AdaptiveTranscript

/-! Padding an adaptive oracle run to the horizon shared by all tapes. The
original transcript stores the most recent batch first, so the new empty
batches form a prefix. Earlier empty replies remain part of the record. -/
namespace Paper01.SingleLog.BatchPadding

open Paper01.Adaptive

variable {Cell Answer Result : Type*}

def pad (ask : Rule Cell Answer) (b : ℕ) : Rule Cell Answer :=
  fun t tr => if t < b then ask t tr else []

def strip (b : ℕ) (tr : Transcript Cell Answer) : Transcript Cell Answer :=
  tr.drop (tr.length-b)

private theorem before (ask : Rule Cell Answer) (oracle : ℕ → Cell → Answer)
    {b t : ℕ} (ht : t≤b) : run (pad ask b) oracle t = run ask oracle t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, pad, if_pos (show t<b by omega), ih (by omega)]

/-- The complete padded history, including any empty batches originally
issued by the shorter rule. The oracle may depend on the round number. -/
theorem run_pad (ask : Rule Cell Answer) (oracle : ℕ → Cell → Answer)
    {b H : ℕ} (hb : b≤H) : run (pad ask b) oracle H =
      List.replicate (H-b) [] ++ run ask oracle b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  induction k with
  | zero => simpa using before ask oracle (le_refl b)
  | succ k ih =>
    rw [Nat.add_succ,run]
    have outside : ¬ b+k < b := by omega
    simp [pad, outside, ih, show b+k+1-b = k+1 by omega, List.replicate_succ]

private theorem count_empty_prefix (tr : Transcript Cell Answer) (k : ℕ) :
    queryCount (List.replicate k [] ++ tr) = queryCount tr := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ, List.cons_append, queryCount,
      List.length_nil, Nat.zero_add] using ih

theorem count_pad (ask : Rule Cell Answer) (oracle : ℕ → Cell → Answer)
    {b H : ℕ} (hb : b≤H) : queryCount (run (pad ask b) oracle H) =
      queryCount (run ask oracle b) := by
  rw [run_pad ask oracle hb, count_empty_prefix]

theorem strip_run (ask : Rule Cell Answer) (oracle : ℕ → Cell → Answer)
    {b H : ℕ} (hb : b≤H) : strip b (run (pad ask b) oracle H) = run ask oracle b := by
  unfold strip
  rw [run_length,run_pad ask oracle hb]
  simpa only [List.length_replicate] using
    List.drop_left (l₁ := List.replicate (H-b) ([] : List (Cell × Answer)))
      (l₂ := run ask oracle b)

theorem decode_pad (decode : Transcript Cell Answer → Result) (ask : Rule Cell Answer)
    (oracle : ℕ → Cell → Answer) {b H : ℕ} (hb : b≤H) :
    decode (strip b (run (pad ask b) oracle H)) = decode (run ask oracle b) :=
  congrArg decode (strip_run ask oracle hb)

#print axioms run_pad
#print axioms count_pad
#print axioms strip_run
#print axioms decode_pad
end Paper01.SingleLog.BatchPadding
