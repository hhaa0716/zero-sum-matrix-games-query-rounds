import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic

/-! Reading finite batches as entry lists and padding after a stopped branch. -/
namespace Paper01.Upper.BatchListPlan
open Finset
variable {C : Type*}

noncomputable def packet : List (Finset C) → ℕ → List C
  | [], _ => []
  | S :: _, 0 => S.toList
  | _ :: rest, j+1 => packet rest j

theorem packet_take (L : List (Finset C)) (t : ℕ) : packet (L.take (t+1)) t = packet L t := by
  induction t generalizing L with
  | zero => cases L <;> rfl
  | succ t ih => cases L with
    | nil => rfl
    | cons s L => exact ih L

/-- Agreement on the entry lists implies agreement throughout every finite
set in the observed prefix, also when the branch stops before the cap. -/
theorem covers (P : C → Prop) (L : List (Finset C)) (t : ℕ)
    (h : ∀ j < t, ∀ c ∈ packet L j, P c) :
    ∀ b ∈ L.take t, ∀ c ∈ b, P c := by
  induction t generalizing L with
  | zero => simp
  | succ t ih =>
    cases L with
    | nil => simp
    | cons s L =>
      intro b hb c hc
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h 0 (by omega) c (by simpa [packet] using hc)
      · apply ih L (fun j hj x hx => h (j+1) (by omega) x hx) b hb c hc

def total : List (Finset C) → ℕ
  | [] => 0
  | b :: tail => b.card + total tail

theorem padding_cost (L : List (Finset C)) (T : ℕ) :
    ∑ t ∈ Finset.range T, (packet L t).length ≤ total L := by
  induction T generalizing L with
  | zero => simp
  | succ T ih =>
    cases L with
    | nil => simp [packet, total]
    | cons S L =>
      rw [Finset.sum_range_succ']
      simpa [packet, total, Nat.add_comm] using Nat.add_le_add_left (ih L) S.card
end Paper01.Upper.BatchListPlan
