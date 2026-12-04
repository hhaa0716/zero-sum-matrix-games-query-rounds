import Mathlib

/-! Iteration of a one-phase expectation. A progress score increases by at
least one except on a low-mass transition or a completed trajectory. -/
namespace Paper01.GapEndManyBound
noncomputable section
variable {S : Type*}
abbrev Kernel (S : Type*) := (S → ℝ) → S → ℝ

def many (K : Kernel S) : ℕ → (S → ℝ) → S → ℝ
  | 0, f, s => f s
  | H+1, f, s => K (many K H f) s

theorem monotone (K : Kernel S)
    (hK : ∀ (f g : S → ℝ), (∀ z, f z ≤ g z) → ∀ s, K f s ≤ K g s)
    (H : ℕ) (f g : S → ℝ) (h : ∀ z, f z ≤ g z) (s : S) :
    many K H f s ≤ many K H g s := by
  induction H generalizing s with
  | zero => exact h s
  | succ _ ih => exact hK _ _ ih s

theorem super (K : Kernel S)
    (hK : ∀ (f g : S → ℝ), (∀ z, f z ≤ g z) → ∀ s, K f s ≤ K g s)
    (f : S → ℝ) (hf : ∀ s, K f s ≤ f s) (H : ℕ) (s : S) :
    many K H f s ≤ f s := by
  induction H generalizing s with
  | zero => exact le_rfl
  | succ _ ih => exact (hK _ _ ih s).trans (hf s)

open scoped Classical in
def below (remaining : S → Prop) (score : S → ℝ) (u : ℝ) (s : S) : ℝ :=
  if remaining s ∧ score s < u then 1 else 0

theorem telescope (K : Kernel S)
    (hK : ∀ (f g : S → ℝ), (∀ z, f z ≤ g z) → ∀ s, K f s ≤ K g s)
    (shift : ∀ (c : ℝ) (f : S → ℝ) (s : S), K (fun z => f z+c) s = K f s+c)
    (remaining : S → Prop) (score : S → ℝ) (ε : ℝ)
    (one : ∀ (u : ℝ) (s : S),
      K (below remaining score (u+1)) s ≤ below remaining score u s+ε)
    (H : ℕ) (u : ℝ) (s : S) :
    many K H (below remaining score (u+H)) s ≤ below remaining score u s+H*ε := by
  induction H generalizing u s with
  | zero => simp [many]
  | succ H ih =>
    simp only [many, Nat.cast_succ]
    rw [show u+((H:ℝ)+1) = (u+1)+H by ring]
    calc
      _ ≤ K (fun z => below remaining score (u+1) z+H*ε) s :=
        hK _ _ (ih (u+1)) s
      _ = _ := shift _ _ _
      _ ≤ (below remaining score u s+ε)+H*ε := by
        linarith only [one u s]
      _ = _ := by ring

end
end Paper01.GapEndManyBound
