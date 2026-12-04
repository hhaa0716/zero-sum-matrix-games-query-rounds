import FrontierPay
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-! Public addresses for the hidden-word family.  Rows and columns have the
same total size; only the first `h` public column blocks carry words. -/
namespace Paper01.FrontEncoding
noncomputable section

abbrev dimension (h l m : ℕ) := (h * (l+1) + 1) * m^(l+1)
abbrev Word (l m : ℕ) := Fin (l+1) → Fin m

private def roleEquiv (h l : ℕ) : Fin (h*(l+1)+1) ≃ FrontPay.RowLabel h l :=
  Fintype.equivOfCardEq (by simp [FrontPay.RowLabel, Nat.mul_add]; omega)

def rowEquiv (h l m : ℕ) : Fin (dimension h l m) ≃
    FrontPay.RowLabel h l × Fin (m^(l+1)) :=
  finProdFinEquiv.symm.trans ((roleEquiv h l).prodCongr (Equiv.refl _))

def rowCode (h l m : ℕ) (i : Fin (dimension h l m)) := rowEquiv h l m i

def rowIndex {h l m : ℕ} (r : FrontPay.RowLabel h l) (x : Fin (m^(l+1))) :
    Fin (dimension h l m) := (rowEquiv h l m).symm (r,x)

@[simp] theorem rowCode_rowIndex {h l m : ℕ} (r : FrontPay.RowLabel h l)
    (x : Fin (m^(l+1))) : rowCode h l m (rowIndex r x) = (r,x) :=
  (rowEquiv h l m).apply_symm_apply _

theorem rowIndex_injective {h l m : ℕ} (r : FrontPay.RowLabel h l) :
    Function.Injective (rowIndex (m:=m) r) := by
  intro x y e
  have hxy := congrArg (rowCode h l m) e
  simpa using congrArg Prod.snd hxy

private theorem phase_bound (h l : ℕ) : h ≤ h*(l+1) := by
  rw [Nat.mul_add, Nat.mul_one]; omega

def colCode (h l m : ℕ) (j : Fin (dimension h l m)) : Option (Fin h × Word l m) :=
  let p := finProdFinEquiv.symm j
  if hp : p.1.val < h then some (⟨p.1.val,hp⟩,finFunctionFinEquiv.symm p.2) else none

def colBlock (h l m : ℕ) (j : Fin (dimension h l m)) : Option (Fin h) :=
  (colCode h l m j).map Prod.fst

def wordAt (h l m : ℕ) (j : Fin (dimension h l m)) : Word l m :=
  finFunctionFinEquiv.symm (finProdFinEquiv.symm j).2

def colIndex {h l m : ℕ} (p : Fin h) (w : Word l m) : Fin (dimension h l m) :=
  finProdFinEquiv (⟨p.val, by have := p.isLt; have := phase_bound h l; omega⟩,
    finFunctionFinEquiv w)

@[simp] theorem colCode_colIndex {h l m : ℕ} (p : Fin h) (w : Word l m) :
    colCode h l m (colIndex p w) = some (p,w) := by
  simp [colCode, colIndex, p.isLt]

@[simp] theorem colBlock_colIndex {h l m : ℕ} (p : Fin h) (w : Word l m) :
    colBlock h l m (colIndex p w) = some p := by simp [colBlock]

@[simp] theorem wordAt_colIndex {h l m : ℕ} (p : Fin h) (w : Word l m) :
    wordAt h l m (colIndex p w) = w := by simp [wordAt,colIndex]

/-- A public spare block is available for every finite word. -/
def spareCol {h l m : ℕ} (w : Word l m) : Fin (dimension h l m) :=
  finProdFinEquiv (Fin.last (h*(l+1)), finFunctionFinEquiv w)

@[simp] theorem colCode_spareCol {h l m : ℕ} (w : Word l m) :
    colCode h l m (spareCol (h:=h) w) = none := by
  simp [colCode,spareCol,not_lt.mpr (phase_bound h l)]

end
end Paper01.FrontEncoding
