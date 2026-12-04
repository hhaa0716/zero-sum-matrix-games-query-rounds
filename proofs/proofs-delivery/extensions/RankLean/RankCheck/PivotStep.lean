import RankCheck.Minimax
import RankCheck.PivotScan

/-! Closed one-step alternative for a saddle certificate of the surrogate:
the paid support scan either certifies the true input or returns a physical
address creating a larger nonsingular minor. -/

namespace RankCheck.Pivot
open Finset Matrix

variable {U V P : Type*} [Fintype U] [Fintype V] [Fintype P] [DecidableEq P]

def Secures (A : Matrix U V ℝ) (p : U → ℝ) (q : V → ℝ) (z : ℝ) : Prop :=
  (∀ i, (∑ j, A i j * q j) ≤ z) ∧ (∀ j, z ≤ ∑ i, p i * A i j)

noncomputable def supportScan (p : U → ℝ) (q : V → ℝ) : Finset (U × V) :=
  open Classical in univ.filter fun a => p a.1 ≠ 0 ∨ q a.2 ≠ 0

theorem supportScan_card (p : U → ℝ) (q : V → ℝ) :
    (supportScan p q).card ≤
      (univ.filter fun i => p i ≠ 0).card * Fintype.card V +
         Fintype.card U * (univ.filter fun j => q j ≠ 0).card := by
  classical
  let rows := univ.filter fun i => p i ≠ 0
  let cols := univ.filter fun j => q j ≠ 0
  have h : supportScan p q = (rows ×ˢ (univ : Finset V)) ∪ (univ ×ˢ cols) := by
    ext a
    simp [supportScan, rows, cols]
  rw [h]
  simpa only [card_product, card_univ, rows, cols] using
      (Finset.card_union_le (rows ×ˢ (univ : Finset V)) ((univ : Finset U) ×ˢ cols))

/-- Includes the locations to be paid, the genuine value inequalities, and
the nonsingularity certificate for the next stage in the same statement. -/
theorem verify_or_grow (A : Matrix U V ℝ) (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0) (p : U → ℝ) (q : V → ℝ) (z : ℝ)
    (cert : Secures (prediction A rows cols) p q z) :
    let bad := disagreements (prediction A rows cols) (supportScan p q) (fun a => A a.1 a.2)
    (bad = ∅ ∧ Secures A p q z) ∨
      (bad.Nonempty ∧ ∀ a ∈ bad,
        (A.submatrix (appendLabel rows a.1) (appendLabel cols a.2)).det ≠ 0) := by
  classical
  dsimp only
  let K := prediction A rows cols
  let S := supportScan p q
  let bad := disagreements K S (fun a => A a.1 a.2)
  change (bad = ∅ ∧ Secures A p q z) ∨ _
  by_cases h : bad = ∅
  · left
    refine ⟨h, ?_⟩
    have agrees (i : U) (j : V) (hij : p i ≠ 0 ∨ q j ≠ 0) : A i j = K i j := by
      by_contra ne
      have hin : (i,j) ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ne⟩
      simp [h] at hin
    constructor
    · intro i
      convert (cert.1 i) using 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : q j = 0
      · simp [hj]
      · rw [agrees i j (Or.inr hj)]
    · intro j
      convert (cert.2 j) using 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i = 0
      · simp [hi]
      · rw [agrees i j (Or.inl hi)]
  · right
    refine ⟨Finset.nonempty_iff_ne_empty.mpr h, ?_⟩
    intro a ha
    exact witness_grows_minor A rows cols hw _ _ (Finset.mem_filter.mp ha).2

end RankCheck.Pivot
