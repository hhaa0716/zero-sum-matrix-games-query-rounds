import Endpoint14.PhysicalValues

/-! Each actual strong or weak hidden tree gives at most three flips per
physical column. Repetitions of the public background row and arbitrary
column repetitions preserve the bound. -/
namespace Endpoint14.TreeSparsity

open AddressBridge TreeWeights TreeDual PrefixCount PhysicalTree Phase Calibration
open scoped BigOperators Classical

abbrev PhysicalRow (a k R g : ℕ) := (Option (CoreRow a k R) ⊕ Fin g) × Bool
abbrev PhysicalCol (a k m g : ℕ) := (CoreCol a k m ⊕ Fin g) × Bool

theorem core_sparsity {a k R m : ℕ} (w : World a k R m) (b : Bool)
    (c : CoreCol a k m) :
    (Finset.univ.filter (fun r => coreEntry w b r c ≠ .zero)).card ≤ 3 := by
  classical
  let f : CoreRows a k ↪ CoreRow a k R := placement (fun t => w (.inl t))
  let z := compressColumns (secret w) c
  let S := Finset.univ.filter (fun i : CoreRows a k => strongBoard i z ≠ 0)
  let inject (i : CoreRows a k) : Option (CoreRow a k R) := some (f i)
  have cover : Finset.univ.filter (fun r => coreEntry w b r c ≠ .zero) ⊆ S.image inject := by
    intro r hr
    have h := (Finset.mem_filter.mp hr).2
    cases r with
    | none => exact False.elim (h rfl)
    | some u =>
      have nonzero : actual w b (u,c) ≠ 0 := by
        intro e
        apply h
        change signedQ (actual w b (u,c)) = .zero
        rw [e]
        decide
      change placeRows f (fun i j => boardFor b i (compressColumns (secret w) j)) u c ≠ 0 at nonzero
      by_cases hu : u ∈ Set.range f
      · obtain ⟨i,rfl⟩ := hu
        rw [placeRows_at] at nonzero
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, nonzero_strong_of_either b i z nonzero⟩,rfl⟩
      · have none (i : CoreRows a k) : f i ≠ u := fun e => hu ⟨i,e⟩
        exact False.elim (nonzero (by simp [placeRows,none]))
  calc
    _ ≤ (S.image inject).card := Finset.card_le_card cover
    _ ≤ S.card := Finset.card_image_le
    _ ≤ 3 := column_sparsity (coreColumn z)

theorem logical_sparsity {a k R m : ℕ} (w : World a k R m) (b : Bool)
    (g : ℕ) (c : CoreCol a k m ⊕ Fin g) :
    (∑ r, if withUnits (coreEntry w b) g r c ≠ .zero then 1 else (0:ℕ)) ≤ 3 := by
  classical
  cases c with
  | inl c =>
    rw [Fintype.sum_sum_type]
    have zero : (∑ i : Fin g, if withUnits (coreEntry w b) g (.inr i) (.inl c) ≠ .zero
        then 1 else (0:ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun h => h rfl)
    rw [zero,Nat.add_zero,Finset.sum_boole]
    exact core_sparsity w b c
  | inr u =>
    rw [Fintype.sum_sum_type]
    have unit_site (v : Fin g) :
        (if withUnits (coreEntry w b) g (.inr v) (.inr u) ≠ .zero then 1 else (0:ℕ)) =
          if v = u then 1 else 0 := by
      by_cases e : v = u <;> simp [withUnits,e]
    have zero : (∑ r : Option (CoreRow a k R), if withUnits (coreEntry w b) g
        (.inl r) (.inr u) ≠ .zero then 1 else (0:ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      exact if_neg (fun h => h rfl)
    rw [zero,Nat.zero_add]
    simp_rw [unit_site]
    simp

theorem physical_flips {a k R m : ℕ} (w : World a k R m) (b : Bool)
    (g : ℕ) (c : PhysicalCol a k m g) :
    (∑ r : PhysicalRow a k R g, if physical w b g r c ≠ bit .zero r.2 c.2
        then 1 else (0:ℕ)) ≤ 3 := by
  rcases c with ⟨j,p⟩
  exact (column_flips (withUnits (coreEntry w b) g) j p).le.trans (logical_sparsity w b g j)

theorem background_row {a k R m : ℕ} (w : World a k R m) (b : Bool) (g : ℕ)
    (p : Bool) (c : PhysicalCol a k m g) :
    physical w b g (.inl none,p) c = bit .zero p c.2 := by
  rcases c with ⟨c|j,d⟩ <;> rfl

/-- Every nonbackground physical row may occur once, while each of the two
background phases and each column may occur arbitrarily many times.
This includes the odd-dimensional copy specified in the paper. -/
theorem layout_flips {a k R m g : ℕ} (w : World a k R m) (b : Bool)
    {I J : Type} [Fintype I] (row : I → PhysicalRow a k R g)
    (col : J → PhysicalCol a k m g)
    (singular : ∀ i i', (row i).1 ≠ .inl none → row i = row i' → i = i') (j : J) :
    (∑ i : I, if physical w b g (row i) (col j) ≠ bit .zero (row i).2 (col j).2
       then 1 else (0:ℕ)) ≤ 3 := by
  classical
  let flip (r : PhysicalRow a k R g) := physical w b g r (col j) ≠ bit .zero r.2 (col j).2
  have H : (Finset.univ.filter (fun i => flip (row i))).card ≤
      (Finset.univ.filter flip).card := by
    apply Finset.card_le_card_of_injOn row
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro i hi i' _ he
      refine singular i i' ?_ he
      intro hbg
      have hf := (Finset.mem_filter.mp hi).2
      have e : row i = (.inl none,(row i).2) := Prod.ext hbg rfl
      exact hf ((congrArg (fun r => physical w b g r (col j)) e).trans
        (background_row w b g (row i).2 (col j)))
  have base := physical_flips w b g (col j)
  rw [Finset.sum_boole] at base ⊢
  exact H.trans base

end Endpoint14.TreeSparsity
