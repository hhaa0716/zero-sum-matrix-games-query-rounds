import SingleLog.PrivateTape
import Mathlib.Data.Finset.Prod

/-! Averaging a pathwise cap on ordered pairs of distinct training slots.
The training word may contain duplicate labels. -/
namespace Paper01.SingleLog.HeldPairSum
open Finset PrivateTape
open scoped BigOperators
noncomputable section

private theorem commute_uniform {X P : Type} [Fintype X] (s : Finset P) (f : X → P → ℝ) :
    uniform (fun x => ∑ p ∈ s, f x p) = ∑ p ∈ s, uniform (fun x => f x p) := by
  unfold uniform
  rw [sum_comm, sum_div]

theorem off_diagonal_average {X : Type} [Fintype X] [Nonempty X] (m : ℕ)
    (event : X → Fin (m+2) × Fin (m+2) → Prop) [∀ x, DecidablePred (event x)]
    (B : ℕ) (p : ℝ)
    (cap : ∀ x, (((univ : Finset (Fin (m+2))).offDiag).filter (event x)).card ≤ B)
    (each : ∀ i j : Fin (m+2), i ≠ j →
      uniform (fun x => if event x (i,j) then (1:ℝ) else 0) = p) :
    p*((m:ℝ)+1)*(m+2) ≤ B := by
  let s := (univ : Finset (Fin (m+2))).offDiag
  have dom (x : X) : (∑ z ∈ s, if event x z then (1:ℝ) else 0) ≤ B := by
    rw [← sum_filter]
    simpa [s] using (show ((s.filter (event x)).card:ℝ) ≤ B by exact_mod_cast cap x)
  have meanBound :
      uniform (fun x => ∑ z ∈ s, if event x z then (1:ℝ) else 0) ≤ B := by
    rw [← uniform_const (U:=X) (B:ℝ)]
    exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => dom x) (Nat.cast_nonneg _)
  rw [commute_uniform] at meanBound
  have meanEq : (∑ z ∈ s, uniform (fun x => if event x z then (1:ℝ) else 0)) =
      s.card*p := by
    calc
      _ = ∑ _z ∈ s, p := sum_congr rfl fun z hz => each z.1 z.2 (mem_offDiag.mp hz).2.2
      _ = _ := by simp
  have count : s.card = (m+1)*(m+2) := by
    dsimp [s]
    rw [offDiag_card,card_univ,Fintype.card_fin]
    rw [show (m+2)*(m+2) = (m+1)*(m+2) + (m+2) by ring, Nat.add_sub_cancel]
  rw [meanEq,count,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at meanBound
  nlinarith only [meanBound]

theorem rest_nonempty {m : ℕ} (hm : 0<m) (i j : Fin (m+2)) (ne : i ≠ j) :
    (((univ : Finset (Fin (m+2))).erase i).erase j).Nonempty := by
  apply card_pos.mp
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

#print axioms off_diagonal_average
end
end Paper01.SingleLog.HeldPairSum
