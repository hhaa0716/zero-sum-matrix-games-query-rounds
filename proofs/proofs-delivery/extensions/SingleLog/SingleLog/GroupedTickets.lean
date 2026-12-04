import SingleLog.PrivateTape

/-! Multiplicities for the first available ticket on a fixed ballot.
The ticket numbers are zero based. The same ambient set of ballots serves
every choice of active labels and weights. -/
namespace Paper01.SingleLog.GroupedTickets
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I]

def offered (b : ℕ) (count : I → ℕ) : Finset (I × Fin b) :=
  univ.filter fun p => p.2.val < count p.1

@[simp] theorem mem_offered {b : ℕ} {count : I → ℕ} {p : I × Fin b} :
    p ∈ offered b count ↔ p.2.val < count p.1 := by simp [offered]

theorem offered_mono {b : ℕ} {c d : I → ℕ} (h : ∀ i, c i ≤ d i) :
    offered b c ⊆ offered b d :=
  fun _ hp => mem_offered.mpr ((mem_offered.mp hp).trans_le (h _))

def split (b : ℕ) (count : I → ℕ) (bound : ∀ i, count i ≤ b) :
    ↥(offered b count) ≃ (Σ i, Fin (count i)) where
  toFun t := ⟨t.val.1, t.val.2.val, mem_offered.mp t.property⟩
  invFun t := ⟨(t.1, ⟨t.2.val, t.2.isLt.trans_le (bound t.1)⟩),
    mem_offered.mpr t.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem offered_card (b : ℕ) (count : I → ℕ) (bound : ∀ i, count i ≤ b) :
    (offered b count).card = ∑ i, count i := by
  simpa only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin]
    using Fintype.card_congr (split b count bound)

theorem offered_nonempty {b : ℕ} {count : I → ℕ} (bound : ∀ i, count i ≤ b)
    (h : ∃ i, 0 < count i) : (offered b count).Nonempty := by
  obtain ⟨i, hi⟩ := h
  exact ⟨(i, ⟨0, hi.trans_le (bound i)⟩), mem_offered.mpr hi⟩

theorem grouped_sum (b : ℕ) (count : I → ℕ) (bound : ∀ i, count i ≤ b)
    (f : I → ℝ) :
    (∑ t : ↥(offered b count), f t.val.1) = ∑ i, (count i : ℝ) * f i := by
  calc
    _ = ∑ p : (Σ i, Fin (count i)), f p.1 :=
      (split b count bound).sum_comp (fun p => f p.1)
    _ = _ := by rw [Fintype.sum_sigma]; simp

theorem grouped_mean (b : ℕ) (count : I → ℕ) (bound : ∀ i, count i ≤ b)
    (f : I → ℝ) :
    PrivateTape.uniform (fun t : ↥(offered b count) => f t.val.1) =
      (∑ i, (count i : ℝ) * f i) / (∑ i, (count i : ℝ)) := by
  rw [PrivateTape.uniform, grouped_sum b count bound f, Fintype.card_coe,
    offered_card b count bound, Nat.cast_sum]

theorem grouped_finset_mean (b : ℕ) (count : I → ℕ) (bound : ∀ i, count i ≤ b)
    (f : I → ℝ) :
    (∑ t ∈ offered b count, f t.1) / (offered b count).card =
      (∑ i, (count i : ℝ) * f i) / (∑ i, (count i : ℝ)) := by
  have h := grouped_mean b count bound f
  rw [PrivateTape.uniform, Fintype.card_coe,
    Finset.sum_coe_sort (offered b count) (fun t => f t.1)] at h
  exact h

/-- Inactive labels offer no tickets. -/
def floorCount (active : Finset I) (scale : ℕ) (w : I → ℝ) (i : I) : ℕ := by
  classical
  exact if i ∈ active then ⌊(scale : ℝ) * w i⌋₊ else 0

omit [Fintype I] in
theorem floor_cap {active : Finset I} {scale b : ℕ} {w : I → ℝ}
    (h : ∀ i ∈ active, (scale : ℝ) * w i ≤ b) (i : I) :
    floorCount active scale w i ≤ b := by
  classical
  by_cases hi : i ∈ active
  · simpa [floorCount, hi] using Nat.floor_le_of_le (h i hi)
  · simp [floorCount, hi]

theorem floor_offered_nonempty {active : Finset I} {scale b : ℕ} {w : I → ℝ}
    (bound : ∀ i ∈ active, (scale : ℝ) * w i ≤ b)
    (positive : ∃ i ∈ active, 1 ≤ (scale : ℝ) * w i) :
    (offered b (floorCount active scale w)).Nonempty := by
  classical
  obtain ⟨i, hi, hw⟩ := positive
  apply offered_nonempty (floor_cap bound)
  exact ⟨i, by simpa [floorCount, hi] using Nat.floor_pos.mpr hw⟩

/-- Removing labels removes precisely their tickets if the surviving weights
agree. This statement includes a ticket with any allowed index. -/
theorem mem_floor_offered_after {b scale : ℕ} {small big : Finset I}
    {w w' : I → ℝ} (hs : small ⊆ big) (hw : ∀ i ∈ small, w' i = w i)
    (t : I × Fin b) :
    t ∈ offered b (floorCount small scale w') ↔
      t ∈ offered b (floorCount big scale w) ∧ t.1 ∈ small := by
  classical
  by_cases h : t.1 ∈ small
  · simp [floorCount, h, hs h, hw _ h]
  · simp [floorCount, h]

theorem floor_mean (active : Finset I) (scale b : ℕ) (w f : I → ℝ)
    (bound : ∀ i ∈ active, ⌊(scale : ℝ) * w i⌋₊ ≤ b) :
    PrivateTape.uniform (fun t : ↥(offered b (floorCount active scale w)) => f t.val.1) =
      (∑ i ∈ active, (⌊(scale : ℝ) * w i⌋₊ : ℝ) * f i) /
      (∑ i ∈ active, (⌊(scale : ℝ) * w i⌋₊ : ℝ)) := by
  classical
  have h i : floorCount active scale w i ≤ b := by
    by_cases hi : i ∈ active <;> simp [floorCount, hi, bound]
  rw [grouped_mean b _ h]
  simp [floorCount, ite_mul]

#print axioms grouped_finset_mean
#print axioms floor_mean
end
end Paper01.SingleLog.GroupedTickets
