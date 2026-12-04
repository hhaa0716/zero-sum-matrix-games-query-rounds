import Endpoint14.SquareLayout

namespace Endpoint14.SquareLayout

/-- The two addresses of each logical index are distinct, including on
odd square boards where the last address is left outside the image. -/
def pairEmbedding (n : ℕ) : Fin (n/2) × Bool ↪ Fin n where
  toFun := fun x => pairIndex x.1 x.2
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    change pairIndex i b = pairIndex j c at e
    have he := congrArg (paired (id : Fin (n/2) → Fin (n/2)) (i,b)) e
    simpa only [paired_pairIndex,id_eq] using he

theorem exists_pairIndex {n : ℕ} (i : Fin n) (h : i.val/2 < n/2) :
    ∃ (j : Fin (n/2)) (b : Bool), pairIndex j b = i := by
  let j : Fin (n/2) := ⟨i.val/2,h⟩
  by_cases even : i.val%2 = 0
  · refine ⟨j,false,Fin.ext ?_⟩
    change 2*(i.val/2)+0 = i.val
    omega
  · refine ⟨j,true,Fin.ext ?_⟩
    change 2*(i.val/2)+1 = i.val
    omega

/-- Nonbackground physical actions occur only at an ordinary paired
position, once for the given logical row and phase. The publicly designated
zero row may have multiple copies in either phase. -/
theorem rowMap_nonpad_inj {a k R g n : ℕ}
    (fit : Fintype.card (RowBase a k R g) ≤ n/2) (i i' : Fin n)
    (nz : (rowMap fit i).1 ≠ .inl none) (eq : rowMap fit i = rowMap fit i') : i = i' := by
  have ordinary (z : Fin n) (nonpad : (rowMap fit z).1 ≠ .inl none) :
      ∃ (j : Fin (n/2)) (b : Bool), pairIndex j b = z := by
    by_cases h : z.val/2 < n/2
    · exact exists_pairIndex z h
    · have e : rowMap fit z = (.inl none,false) :=
        paired_unpaired _ _ z (Nat.le_of_not_gt h)
      exact False.elim (nonpad (congrArg Prod.fst e))
  have nz' : (rowMap fit i').1 ≠ .inl none := eq ▸ nz
  obtain ⟨j,b,rfl⟩ := ordinary i nz
  obtain ⟨j',b',rfl⟩ := ordinary i' nz'
  simp only [rowMap,paired_pairIndex,Prod.mk.injEq] at eq
  simp only [rowMap,paired_pairIndex] at nz
  have uniq := nonpad_row_unique (.inl none) fit (logicalRow (.inl none) fit j) nz.symm
  have jj : j = j' := uniq.unique rfl eq.1.symm
  rw [jj,eq.2]

end Endpoint14.SquareLayout
