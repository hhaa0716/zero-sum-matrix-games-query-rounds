import GapMaskWeighted

/-! Converting adaptive target-bit recovery into a total paid-query
inequality for every fixed random tape, without a pathwise cost cap. -/
namespace Paper01.GapMaskWeightCost
open Adaptive GapMaskOracle Finset
open scoped Classical
noncomputable section
variable {I C A : Type*} [Fintype I]

private theorem one_add_le_power (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem paid (ask : Rule C A) (board : Mask I → C → A) (addr : C → Option I)
    (locality : Local board addr) (R : ℕ) (D : Transcript C A → Finset I)
    (S : Finset (Mask I)) (m : ℕ)
    (large : ∀ u ∈ S, m ≤ (D (history ask board R u)).card)
    (recover : ∀ u ∈ S, ∀ v ∈ S, history ask board R u = history ask board R v →
      ∀ i ∈ D (history ask board R u), u i = v i) :
    (m+1) * S.card ≤ (∑ u : Mask I, queryCount (history ask board R u)) + 2^(Fintype.card I) := by
  classical
  let charge (u : Mask I) := queryCount (history ask board R u)
  let unseen (u : Mask I) := (D (history ask board R u) \ seen ask board addr R u).card
  have point (u : Mask I) (hu : u ∈ S) : m+1 ≤ charge u + 2^(unseen u) := by
    have size : (D (history ask board R u)).card ≤ unseen u + (seen ask board addr R u).card :=
      card_le_card_sdiff_add_card
    have paid : (seen ask board addr R u).card ≤ charge u := seen_le_paid ask board addr R u
    have lo := large u hu
    have weight := one_add_le_power (unseen u)
    omega
  have moment := GapMaskWeighted.packing ask board addr locality R D S recover
  calc
    (m+1) * S.card = ∑ _u ∈ S, (m+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ S, (charge u + 2^(unseen u)) := sum_le_sum point
    _ = (∑ u ∈ S, charge u) + ∑ u ∈ S, 2^(unseen u) := sum_add_distrib
    _ ≤ _ := Nat.add_le_add (sum_le_sum_of_subset (subset_univ _)) moment

#print axioms paid
end
end Paper01.GapMaskWeightCost
