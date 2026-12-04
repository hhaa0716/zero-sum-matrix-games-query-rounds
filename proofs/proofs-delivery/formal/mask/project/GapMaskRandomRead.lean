import GapMaskRandomBoard

/-! A single paid batch after the entire public column preview. The
queries and the decoder may depend on all previewed values. -/
namespace Paper01.GapMaskRandomRead
open BinaryReduction.FrontTwoBatch FrontHistLocal
open Finset GapMaskRandomBoard
open scoped Classical
noncomputable section
variable {n m : ℕ}

def preview (free : Finset (Fin n)) (A : Board n) : Board n :=
  fun a => if a.2 ∈ free then A a else 0

def estimate (free : Finset (Fin n)) (ask : Board n → List (Cell n))
    (out : Board n → List (Cell n × ℚ) → ℝ) (A : Board n) : ℝ :=
  let pub := preview free A
  out pub ((ask pub).map fun a => (a,A a))

def exposed (tag : Fin n → Fin m) (free : Finset (Fin n))
    (ask : Board n → List (Cell n)) : Finset (Fin m × Fin n) :=
  (univ ×ˢ free) ∪ ((ask (preview free (ones n))).map fun a => (tag a.1,a.2)).toFinset

theorem card_exposed (tag : Fin n → Fin m) (free : Finset (Fin n))
    (ask : Board n → List (Cell n)) :
    (exposed tag free ask).card ≤ m * free.card + (ask (preview free (ones n))).length := by
  unfold exposed
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · simp [card_product]
  · exact (List.toFinset_card_le _).trans_eq (List.length_map ..)

/-- Actual distinct paid entries after discarding the already supplied columns. -/
def charged (free : Finset (Fin n)) (ask : Board n → List (Cell n)) : ℕ :=
  ((ask (preview free (ones n))).toFinset.filter (fun a => a.2 ∉ free)).card

theorem card_exposed_paid (tag : Fin n → Fin m) (free : Finset (Fin n))
    (ask : Board n → List (Cell n)) :
    (exposed tag free ask).card ≤ m * free.card + charged free ask := by
  let L := ask (preview free (ones n))
  let paid := L.toFinset.filter (fun a => a.2 ∉ free)
  let lift (a : Cell n) := (tag a.1,a.2)
  have cover : exposed tag free ask ⊆ (univ ×ˢ free) ∪ paid.image lift := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact mem_union_left _ h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      by_cases hf : a.2 ∈ free
      · exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,hf⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨a,mem_filter.mpr ⟨List.mem_toFinset.mpr ha,hf⟩,rfl⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (by simp [card_product]) card_image_le))

theorem estimate_eq (tag : Fin n → Fin m) (free : Finset (Fin n))
    (ask : Board n → List (Cell n)) (out : Board n → List (Cell n × ℚ) → ℝ)
    (g : Fin m) (j : Fin n) (miss : (g,j) ∉ exposed tag free ask) :
    estimate free ask out (strong tag g j) = estimate free ask out (weak j) := by
  have jf : j ∉ free := fun hj => miss (mem_union_left _ (mem_product.mpr ⟨mem_univ _,hj⟩))
  have base (A : Board n) (hA : ∀ a : Cell n, a.2 ≠ j → A a = ones n a) :
      preview free A = preview free (ones n) := by
    funext a
    by_cases ha : a.2 ∈ free
    · have neq : a.2 ≠ j := fun eq => jf (eq ▸ ha)
      simp [preview,ha,hA a neq]
    · simp [preview,ha]
  unfold estimate
  rw [base _ (strong_off tag g j),base _ (weak_off j)]
  dsimp only
  congr 1
  apply List.map_congr_left
  intro a ha
  have no : ¬(tag a.1 = g ∧ a.2 = j) := by
    rintro ⟨hg,hj⟩
    apply miss
    apply mem_union_right
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨a,ha,Prod.ext hg hj⟩
  rw [agree_off tag g j a no]

#print axioms card_exposed
#print axioms card_exposed_paid
#print axioms estimate_eq
end
end Paper01.GapMaskRandomRead
