import FrontHistLocal

/-! The binary inputs in the first-batch local value obstruction. -/
namespace Paper01.NeedleValue
open BinaryReduction.FrontTwoBatch
variable {n : ℕ}

def strong (i : Fin n) (a : Cell n) : ℚ :=
  if a.1 = i then 1 else 0

def weak (i j : Fin n) (a : Cell n) : ℚ :=
  if a.1 = i then (if a.2 = j then 0 else 1) else 0

theorem agree_off (i j : Fin n) (a : Cell n) (h : a ≠ (i,j)) :
    strong i a = weak i j a := by
  rcases a with ⟨r,c⟩
  by_cases hr : r = i <;> by_cases hc : c = j <;> simp_all [strong,weak]

theorem binary_strong (i : Fin n) (a : Cell n) :
    strong i a = 0 ∨ strong i a = 1 := by
  unfold strong; split <;> simp

theorem binary_weak (i j : Fin n) (a : Cell n) :
    weak i j a = 0 ∨ weak i j a = 1 := by
  by_cases hr : a.1 = i <;> by_cases hc : a.2 = j <;> simp [weak,hr,hc]

end Paper01.NeedleValue
