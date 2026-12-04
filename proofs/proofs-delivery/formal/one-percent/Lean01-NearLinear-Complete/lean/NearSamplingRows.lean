import UniformCompletion

/-! Exact row-label counting in the supplementary near-linear-budget
construction. A row ordering is one uniform permutation. Conditioning fixes
the *individual* labels at the exposed positions, with arbitrary
unexposed labels still free. -/
namespace Paper01.NearSamplingRows

open Finset Lean01.UniformCompletion
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def fiber (S : Finset α) (base : Equiv.Perm α) : Finset (Equiv.Perm α) :=
  univ.filter (fun w => ∀ b ∈ S, w b = base b)

@[simp] theorem mem_fiber (S : Finset α) (base w : Equiv.Perm α) :
    w ∈ fiber S base ↔ ∀ b ∈ S, w b = base b := by simp [fiber]

theorem card_pos (S : Finset α) (base : Equiv.Perm α) : 0 < (fiber S base).card :=
  Finset.card_pos.mpr ⟨base, (mem_fiber ..).mpr fun _ _ => rfl⟩

private theorem whole_unit (S : Finset α) (base : Equiv.Perm α) :
    wholeFiber S (∅ : Finset Unit) base (Equiv.refl Unit) =
      (fiber S base) ×ˢ (univ : Finset (Equiv.Perm Unit)) := by
  ext p
  simp only [wholeFiber, mem_filter, mem_univ, true_and, mem_product, mem_fiber, and_true]
  simp

private theorem ambient_remaining (S : Finset α) :
    Fintype.card (Remaining S) = Fintype.card α - S.card := by
  simp [Remaining, Fintype.card_subtype_compl]

/-- At a single unexposed position every currently available row label has
exactly the same count. The known row labels need not be the first labels. -/
theorem row_exact (S : Finset α) (base : Equiv.Perm α) (b u : α) (hb : b ∉ S) (hu : u ∉ S) :
    ((fiber S base).filter (fun w => w b = base u)).card * (Fintype.card α-S.card) =
        (fiber S base).card := by
  classical
  let one : Remaining (∅ : Finset Unit) := ⟨(), by simp⟩
  have h := full_cell_exact S (∅ : Finset Unit) base (Equiv.refl Unit)
    (⟨b,hb⟩ : Remaining S) ⟨u,hu⟩ one one
  have filt : ((wholeFiber S (∅ : Finset Unit) base (Equiv.refl Unit)).filter
      (fun w => (w.1 b, w.2 one.val) = (base u, Equiv.refl Unit one.val))) =
      ((fiber S base).filter (fun w => w b = base u)) ×ˢ (univ : Finset (Equiv.Perm Unit)) := by
    ext w
    simp only [whole_unit, mem_filter, mem_product, mem_univ, and_true, Prod.mk.injEq]
  rw [filt, whole_unit] at h
  simpa [Fintype.card_prod, ambient_remaining] using h

/-- For arbitrary physical row labels the equality may become zero on
the left if the target label has already been revealed. -/
theorem row_bound (S : Finset α) (base : Equiv.Perm α) (b q : α) (hb : b ∉ S) :
    ((fiber S base).filter (fun w => w b = q)).card * (Fintype.card α-S.card) ≤
      (fiber S base).card := by
  have h := full_row_count S (∅ : Finset Unit) base (Equiv.refl Unit)
    (⟨b,hb⟩ : Remaining S) q
  rw [whole_unit, filter_product_left (fun w : Equiv.Perm α => w b = q)] at h
  simpa [ambient_remaining] using h

/-- The conditional row hit bound for any set of still-hidden positions.
Events in the union can be counted without assuming they are independent. -/
theorem rows_bound (S T : Finset α) (base : Equiv.Perm α) (q : α)
    (disj : ∀ b ∈ T, b ∉ S) :
    ((fiber S base).filter (fun w => ∃ b ∈ T, w b = q)).card * (Fintype.card α-S.card) ≤
      T.card * (fiber S base).card := by
  classical
  let W := fiber S base
  let E (b : α) := W.filter (fun w => w b = q)
  have split : W.filter (fun w => ∃ b ∈ T, w b = q) = T.biUnion E := by
    ext w
    simp only [mem_filter, mem_biUnion, E]
    constructor
    · rintro ⟨hw,b,hb,hit⟩
      exact ⟨b,hb,hw,hit⟩
    · rintro ⟨b,hb,hw,hit⟩
      exact ⟨hw,b,hb,hit⟩
  change (W.filter _).card * _ ≤ T.card * W.card
  rw [split]
  calc
    _ ≤ (∑ b ∈ T, (E b).card) * (Fintype.card α - S.card) :=
      Nat.mul_le_mul_right _ (Finset.card_biUnion_le ..)
    _ = ∑ b ∈ T, (E b).card * (Fintype.card α - S.card) := sum_mul ..
    _ ≤ ∑ _b ∈ T, W.card := sum_le_sum fun b h => row_bound S base b q (disj b h)
    _ = _ := by simp

def «prefix» (n h : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < h)
def rowRanks (n h r : ℕ) : Finset (Fin n) := univ.filter (fun i => h ≤ i.val ∧ i.val < r)

@[simp] theorem mem_prefix {n h : ℕ} (b : Fin n) : b ∈ «prefix» n h ↔ b.val < h := by simp [«prefix»]
@[simp] theorem mem_rowRanks {n h r : ℕ} (b : Fin n) :
    b ∈ rowRanks n h r ↔ h ≤ b.val ∧ b.val < r := by simp [rowRanks]

theorem prefix_card_le (n h : ℕ) : («prefix» n h).card ≤ h := by
  let f (b : ↥(«prefix» n h)) : Fin h := ⟨b.1.val, (mem_prefix b.1).mp b.2⟩
  have inj : Function.Injective f := fun b c he => Subtype.ext (Fin.ext (congrArg (fun z : Fin h => z.val) he))
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem prefix_card {n h : ℕ} (hn : h ≤ n) : («prefix» n h).card = h := by
  let e : ↥(«prefix» n h) ≃ Fin h :=
    { toFun := fun b => ⟨b.1.val, (mem_prefix b.1).mp b.2⟩
      invFun := fun c => ⟨⟨c.val, c.isLt.trans_le hn⟩, (mem_prefix _).mpr c.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr e

theorem rowRanks_card (n h r : ℕ) : (rowRanks n h r).card ≤ r := by
  have inc : rowRanks n h r ⊆ «prefix» n r := fun b hb => (mem_prefix b).mpr ((mem_rowRanks b).mp hb).2
  exact (card_le_card inc).trans (prefix_card_le n r)

/-- Hardness application: the queried label can be any remaining
marked row, h ≤ b < r. The looser denominator n-r is uniform in the prefix
of the simulator. -/
theorem future_row_bound {n : ℕ} (base : Equiv.Perm (Fin n)) (h r : ℕ) (hr : h ≤ r) (q : Fin n) :
    ((fiber («prefix» n h) base).filter
      (fun p => ∃ b : Fin n, h≤b.val ∧ b.val<r ∧ p b=q)).card * (n-r) ≤
      r*(fiber («prefix» n h) base).card := by
  have disj (b : Fin n) (hb : b ∈ rowRanks n h r) : b ∉ «prefix» n h :=
    fun he => (not_lt_of_ge ((mem_rowRanks b).mp hb).1) ((mem_prefix b).mp he)
  have cnt := rows_bound («prefix» n h) (rowRanks n h r) base q disj
  apply le_trans _ (cnt.trans (Nat.mul_le_mul_right _ (rowRanks_card n h r)))
  apply Nat.mul_le_mul
  · apply card_le_card
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    obtain ⟨hf,b,hbr,hlt,he⟩ := hp
    exact ⟨hf,b,(mem_rowRanks b).mpr ⟨hbr,hlt⟩,he⟩
  · rw [Fintype.card_fin]
    exact Nat.sub_le_sub_left ((prefix_card_le n h).trans hr) n

theorem future_row_ratio {n : ℕ} (base : Equiv.Perm (Fin n)) (h r : ℕ)
    (hr : h ≤ r) (hn : r < n) (q : Fin n) :
    (((fiber («prefix» n h) base).filter
      (fun p => ∃ b : Fin n, h≤b.val ∧ b.val<r ∧ p b=q)).card : ℝ) /
       (fiber («prefix» n h) base).card ≤ (r:ℝ)/((n-r:ℕ):ℝ) := by
  have pos : 0 < ((fiber («prefix» n h) base).card : ℝ) := by exact_mod_cast card_pos _ _
  have den : (0:ℝ) < (n-r:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  exact (div_le_div_iff₀ pos den).mpr (by exact_mod_cast future_row_bound base h r hr q)

#print axioms row_exact
#print axioms future_row_ratio
end Paper01.NearSamplingRows


