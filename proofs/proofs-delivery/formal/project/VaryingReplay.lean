import VaryingSeed

namespace Paper01.Upper.VaryingReplay

variable {X Z : Type*} {S : ℕ → Type*}

def replayState (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (seed : ℕ → Z) (x₀ : X) : ℕ → X
  | 0 => x₀
  | j+1 =>
    let x := replayState sample step seed x₀ j
    step j x (sample j x (seed j))

theorem split_replay (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (seed : ℕ → Z) (x₀ : X) (k t : ℕ) :
    VaryingSeed.run sample step k t (replayState sample step seed x₀ t) (fun i => seed (t+i.val))
      = replayState sample step seed x₀ (t+k) := by
  induction k generalizing t with
  | zero => simp [VaryingSeed.run]
  | succ k ih =>
    simp only [VaryingSeed.run, Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have htail : (fun j : Fin k => seed (t+(j.val+1))) = (fun j => seed (t+1+j.val)) := by
      funext j
      rw [show t + (j.val+1) = t+1+j.val by omega]
    rw [htail]
    change VaryingSeed.run sample step k (t+1) (replayState sample step seed x₀ (t+1)) _ = _
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (t+1)

end Paper01.Upper.VaryingReplay
