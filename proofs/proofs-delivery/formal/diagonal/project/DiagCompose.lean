import AdaptiveTranscript

/-! Sequential composition of adaptive batch policies, using the actual history
and oracle of paper 01. Histories are stored newest batch first. -/
namespace Paper01.DiagCompose
open Adaptive
variable {C V K : Type*}

def join (r : ℕ) (coarse : Rule C V) (key : Transcript C V → K)
    (fine : K → Rule C V) : Rule C V :=
  fun j h => if j < r then coarse j h
    else fine (key (h.drop (j-r))) (j-r) (h.take (j-r))

theorem run_prefix (r : ℕ) (coarse : Rule C V) (key : Transcript C V → K)
    (fine : K → Rule C V) (A : C → V) (t : ℕ) (h : t ≤ r) :
    run (join r coarse key fine) (fun _ => A) t = run coarse (fun _ => A) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : t < r := by omega
    simp only [run, join, ht, if_true, ih ht.le]

theorem run_join (r t : ℕ) (coarse : Rule C V) (key : Transcript C V → K)
    (fine : K → Rule C V) (A : C → V) :
    run (join r coarse key fine) (fun _ => A) (r+t) =
      run (fine (key (run coarse (fun _ => A) r))) (fun _ => A) t ++
        run coarse (fun _ => A) r := by
  induction t with
  | zero => exact run_prefix r coarse key fine A r le_rfl
  | succ t ih =>
    rw [show r+(t+1)=(r+t)+1 by omega, run, ih]
    let fst := run coarse (fun _ => A) r
    let snd := run (fine (key fst)) (fun _ => A) t
    have len : snd.length = t := run_length .. 
    have drop : (snd ++ fst).drop t = fst := by rw [←len]; simp
    have take : (snd ++ fst).take t = snd := by rw [←len]; simp
    have splitRound : join r coarse key fine (r+t) (snd++fst) = fine (key fst) t snd := by
      simp only [join, show ¬r+t<r by omega, if_false, Nat.add_sub_cancel_left, drop, take]
    change (List.map _ (join r coarse key fine (r+t) (snd++fst))) :: (snd++fst) =
      run (fine (key fst)) (fun _ => A) (t+1) ++ fst
    rw [splitRound]
    rfl

theorem paid_append (xs ys : Transcript C V) :
    queryCount (xs ++ ys) = queryCount xs + queryCount ys := by
  induction xs with
  | nil => simp [queryCount]
  | cons a xs ih => simp [queryCount, ih, Nat.add_assoc]

/-- Output functions see exactly the two observations from the respective stages. -/
def decode {Z : Type*} (t : ℕ) (key : Transcript C V → K)
    (out : K → Transcript C V → Z) (h : Transcript C V) : Z :=
  out (key (h.drop t)) (h.take t)

theorem decode_run {Z : Type*} (r t : ℕ) (coarse : Rule C V) (key : Transcript C V → K)
    (fine : K → Rule C V) (out : K → Transcript C V → Z) (A : C → V) :
    decode t key out (run (join r coarse key fine) (fun _ => A) (r+t)) =
      let b := key (run coarse (fun _ => A) r)
      out b (run (fine b) (fun _ => A) t) := by
  rw [run_join]
  let a := run coarse (fun _ => A) r
  let b := run (fine (key a)) (fun _ => A) t
  have len : b.length = t := run_length ..
  change out (key ((b ++ a).drop t)) ((b ++ a).take t) = out (key a) b
  rw [← len]
  simp

#print axioms run_join
#print axioms decode_run
end Paper01.DiagCompose

