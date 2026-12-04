import SparseMatching

/-! An address can expose a specified free binary input bit; public canonical
entries have no associated bit. Repeat addresses need not be special-cased. -/
namespace Paper01.GapScalarMask
open Adaptive PathCollision ValueQueryModel Upper.SparseMatching
open scoped Classical
noncomputable section
variable {α Ω : Type*} [DecidableEq α] {n : ℕ}

def mask (asset : Cell n → Option α) (qs : List (Cell n)) : Finset α :=
  (qs.filterMap asset).toFinset

theorem mask_card (asset : Cell n → Option α) (qs : List (Cell n)) :
    (mask asset qs).card ≤ qs.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le ..)

theorem observation (asset : Cell n → Option α) (board : (α → Bool) → MatrixInput n)
    (localized : ∀ u v j, (∀ a, asset j = some a → u a = v a) →
      board u j.1 j.2 = board v j.1 j.2)
    (ask : Ω → Rule (Cell n) ℚ) (ω : Ω) (u v : α → Bool)
    (agree : ∀ a ∈ mask asset (ask ω 0 []), u a = v a) :
    observe ask 1 (board u) ω = observe ask 1 (board v) ω := by
  apply run_eq_on_simulated_queries
  intro t ht j hj
  have tz : t = 0 := by omega
  subst t
  apply localized u v j
  intro a ha
  exact agree a (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨j,hj,ha⟩))

theorem observation_of {X : Type*} (asset : Cell n → Option α)
    (getBit : X → α → Bool) (board : X → MatrixInput n)
    (localized : ∀ u v j, (∀ a, asset j = some a → getBit u a = getBit v a) →
      board u j.1 j.2 = board v j.1 j.2)
    (ask : Ω → Rule (Cell n) ℚ) (ω : Ω) (u v : X)
    (agree : ∀ a ∈ mask asset (ask ω 0 []), getBit u a = getBit v a) :
    observe ask 1 (board u) ω = observe ask 1 (board v) ω := by
  apply run_eq_on_simulated_queries
  intro t ht j hj
  have tz : t = 0 := by omega
  subst t
  apply localized u v j
  intro a ha
  exact agree a (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨j,hj,ha⟩))

#print axioms mask_card
#print axioms observation
#print axioms observation_of
end
end Paper01.GapScalarMask
