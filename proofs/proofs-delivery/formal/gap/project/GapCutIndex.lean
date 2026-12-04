import GapCutProgress

namespace Paper01.GapCutFinite
open Finset GapCutFit GapCutProgress
noncomputable section
variable {H : ℕ} {α : Type*}

def extend (f : Fin (H+1) → α) (k : ℕ) := f ⟨min k H, by omega⟩

@[simp] theorem extend_at (f : Fin (H+1) → α) (i : Fin (H+1)) : extend f i.val = f i := by
  unfold extend
  congr 1
  apply Fin.ext
  exact min_eq_left (by omega)

theorem extend_mono [Preorder α] (f : Fin (H+1) → α) (hm : Monotone f) : Monotone (extend f) :=
  fun _ _ hab => hm (min_le_min_right H hab)

def cumulative (f : Fin (H+1) → α) (k : ℕ) := extend f (k-1)

theorem cumulative_mono [Preorder α] (f : Fin (H+1) → α) (hm : Monotone f) :
    Monotone (cumulative f) := fun _ _ hab => extend_mono f hm (Nat.sub_le_sub_right hab 1)

@[simp] theorem levels_cumulative (f : Fin (H+1) → α) : levels (cumulative f) = f := by
  funext i
  simp [levels,cumulative]

@[simp] theorem levels_limits (u : Fin (H+1) → ℝ) (B : ℝ) :
    levels (limits (extend u) B) = (fun i : Fin (H+1) => B / u i) := by
  funext i
  simp [levels,limits]

theorem sum_extend (f : Fin (H+1) → ℝ) : ∑ i ∈ range (H+1), extend f i = ∑ i, f i := by
  rw [←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => extend_at f i)


end
end Paper01.GapCutFinite
