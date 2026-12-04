import DensePrefix
import UniformTree

/-! The coin used for each dense inner step may be read from the final
sampled tape. All later writes preserve its action and its active rows. -/

namespace Paper01.Upper.DenseSeedSlot
open DenseStage DensePrefix

variable {n N k : ℕ} {Z : Type*}

def slot (tape : Tape n N k) (t : ℕ) : Atom n N k :=
  (tape.covered t, tape.dualRows t, tape.estimatedCols t)

private theorem prior_slot (sample : ℕ → Tape n N k → Z → Atom n N k)
    (T t : ℕ) (tape : Tape n N k) (z : Fin T → Z) {j : ℕ} (hj : j < t) :
    slot (UniformTree.run sample write T t tape z) j = slot tape j := by
  induction T generalizing t tape with
  | zero => rfl
  | succ T ih =>
    rw [UniformTree.run, ih (t+1) _ _ (by omega)]
    simp [slot, write, Nat.ne_of_lt hj]

private theorem prior_rows (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (sample : ℕ → Tape n N k → Z → Atom n N k) (T t : ℕ) (tape : Tape n N k)
    (z : Fin T → Z) {j : ℕ} (hj : j ≤ t) :
    branchRows A B (UniformTree.run sample write T t tape z) v δ L j =
      branchRows A B tape v δ L j := by
  induction T generalizing t tape with
  | zero => rfl
  | succ T ih =>
    rw [UniformTree.run, ih (t+1) _ _ (by omega)]
    exact branchRows_write_before A B tape v δ L t _ hj

private theorem slot_at_offset (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (f : Set (Fin n) → Z → Atom n N k) (T t : ℕ)
    (tape : Tape n N k) (z : Fin T → Z) (r : Fin T) :
    let out := UniformTree.run (fun j h u => f (branchRows A B h v δ L j) u) write T t tape z
    slot out (t + r.val) = f (branchRows A B out v δ L (t + r.val)) (z r) := by
  dsimp only
  let sample (j : ℕ) (h : Tape n N k) (u : Z) := f (branchRows A B h v δ L j) u
  induction T generalizing t tape with
  | zero => exact Fin.elim0 r
  | succ T ih =>
    let next := write t tape (sample t tape (z 0))
    let tail (i : Fin T) := z i.succ
    let out := UniformTree.run sample write T (t+1) next tail
    change slot out (t + r.val) = f (branchRows A B out v δ L (t + r.val)) (z r)
    refine Fin.cases ?_ (fun j => ?_) r
    · simp only [Fin.val_zero, Nat.add_zero]
      have hs := prior_slot sample T (t+1) next tail (j := t) (by omega)
      have hr := prior_rows A B v δ L sample T (t+1) next tail (j := t) (by omega)
      change slot (UniformTree.run sample write T (t+1) next tail) t =
        f (branchRows A B (UniformTree.run sample write T (t+1) next tail) v δ L t) (z 0)
      rw [hs, hr, show branchRows A B next v δ L t = branchRows A B tape v δ L t from
        branchRows_write_before A B tape v δ L t _ (by rfl)]
      simp [slot, next, sample]
    · have eqIdx : t + j.succ.val = (t+1) + j.val := by simp [Fin.val_succ]; omega
      rw [eqIdx]
      exact ih (t+1) next tail j

/-- The recorded block at step `r` is the draw on its own private seed
conditioned on exactly the active rows determined before that step. -/
theorem slot_at (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (f : Set (Fin n) → Z → Atom n N k) (T : ℕ)
    (h : Tape n N k) (z : Fin T → Z) (r : Fin T) :
    let out := UniformTree.run (fun j tape seed => f (branchRows A B tape v δ L j) seed)
      write T 0 h z
    slot out r = f (branchRows A B out v δ L r) (z r) := by
  simpa only [Nat.zero_add] using slot_at_offset A B v δ L f T 0 h z r

#print axioms slot_at
end Paper01.Upper.DenseSeedSlot
