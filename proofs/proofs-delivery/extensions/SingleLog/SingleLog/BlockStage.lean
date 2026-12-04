import Mathlib.Data.Fin.Tuple.Basic

/-! A crossing at one of the adaptively selected blocks has an ordinary
stage index on the same finite tape. -/
namespace Paper01.SingleLog.BlockStage

variable {S U : Type*}

def occurs (advance : ℕ → S → U → S) (hit : ℕ → S → U → Prop) :
    (b a : ℕ) → S → (Fin b → U) → Prop
  | 0, _, _, _ => False
  | b+1, a, x, w => hit a x (w 0) ∨
      occurs advance hit b (a+1) (advance a x (w 0)) (Fin.tail w)

def stepAt (advance : ℕ → S → U → S) (a : ℕ) (x : S) (w : ℕ → U) : ℕ → S
  | 0 => x
  | t+1 => advance (a+t) (stepAt advance a x w t) (w t)

def stepNat (advance : ℕ → S → U → S) (x : S) (w : ℕ → U) : ℕ → S :=
  stepAt advance 0 x w

noncomputable def streamNat [Nonempty U] {b : ℕ} (w : Fin b → U) (j : ℕ) : U :=
  if h : j < b then w ⟨j,h⟩ else Classical.choice inferInstance

@[simp] theorem streamNat_fin [Nonempty U] {b : ℕ} (w : Fin b → U) (i : Fin b) :
    streamNat w i.val = w i := by simp [streamNat, i.isLt]

theorem stepAt_shift (advance : ℕ → S → U → S) (a : ℕ) (x : S) (w : ℕ → U)
    (t : ℕ) : stepAt advance (a+1) (advance a x (w 0)) (fun k => w (k+1)) t =
      stepAt advance a x w (t+1) := by
  induction t with
  | zero => simp [stepAt]
  | succ t ih =>
    simp only [stepAt, ih]
    rw [Nat.add_right_comm a 1 t]
    rfl

theorem occurs_iff_at (advance : ℕ → S → U → S) (hit : ℕ → S → U → Prop)
    (b a : ℕ) (x : S) (w : ℕ → U) :
    occurs advance hit b a x (fun j => w j.val) ↔
      ∃ j : Fin b, hit (a+j.val) (stepAt advance a x w j.val) (w j.val) := by
  induction b generalizing a x w with
  | zero => simp [occurs]
  | succ b ih =>
    change (hit a x (w 0) ∨
      occurs advance hit b (a+1) (advance a x (w 0)) (fun j => w (j.val+1))) ↔ _
    rw [ih (a+1) (advance a x (w 0)) (fun k => w (k+1))]
    constructor
    · rintro (h | ⟨j,h⟩)
      · exact ⟨0, by simpa [stepAt] using h⟩
      · refine ⟨j.succ, ?_⟩
        rw [stepAt_shift] at h
        simpa [Nat.add_assoc,Nat.add_comm 1] using h
    · rintro ⟨j,h⟩
      refine Fin.cases ?_ (fun k => ?_) j h
      · exact fun h₀ => Or.inl (by simpa [stepAt] using h₀)
      · intro hk
        refine Or.inr ⟨k,?_⟩
        rw [stepAt_shift]
        simpa [Nat.add_assoc,Nat.add_comm 1] using hk

theorem occurs_iff [Nonempty U] (advance : ℕ → S → U → S) (hit : ℕ → S → U → Prop)
    {T : ℕ} (x : S) (w : Fin T → U) :
    occurs advance hit T 0 x w ↔
      ∃ t : Fin T, hit t.val (stepNat advance x (streamNat w) t.val) (w t) := by
  simpa only [streamNat_fin, Nat.zero_add, stepNat] using
    occurs_iff_at advance hit T 0 x (streamNat w)

#print axioms occurs_iff
end Paper01.SingleLog.BlockStage
