import Endpoint14.Phase

namespace Endpoint14.Examples

open HiddenPath Phase Entry

/-- The four columns are u+v, v-u, u+b-v, u+a-b. The alternate
completion drops only the negative term in the last column. -/
def four (keep : Bool) : Fin 4 → Fin 4 → Entry :=
  ![![pos, neg, pos, pos], ![pos, pos, neg, zero], ![zero, zero, zero, pos],
    ![zero, zero, pos, if keep then neg else zero]]

private def rowTrue : Strategy (Fin 4) where
  weight := ![0, 1/6, 1/2, 1/3]
  nonneg := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

private def colTrue : Strategy (Fin 4) where
  weight := ![0, 1/2, 1/3, 1/6]
  nonneg := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

private def rowFalse : Strategy (Fin 4) where
  weight := ![0, 1/4, 1/4, 1/2]
  nonneg := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

private def colFalse : Strategy (Fin 4) where
  weight := ![0, 1/2, 1/4, 1/4]
  nonneg := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

theorem four_with_negative : HasValue (fun i j => (four true i j).pay) (1/6) := by
  refine ⟨rowTrue,colTrue,?_,?_⟩ <;> intro i <;> fin_cases i <;>
    norm_num [rowTrue, colTrue, payoff, four, Entry.pay, Fin.sum_univ_succ]

theorem four_without_negative : HasValue (fun i j => (four false i j).pay) (1/4) := by
  refine ⟨rowFalse,colFalse,?_,?_⟩ <;> intro i <;> fin_cases i <;>
    norm_num [rowFalse, colFalse, payoff, four, Entry.pay, Fin.sum_univ_succ]

theorem four_binary_values :
    HasValue (binaryBoard (four true)) (7/12) ∧ HasValue (binaryBoard (four false)) (5/8) := by
  constructor
  · convert binary_value (four true) four_with_negative using 1
    norm_num
  · convert binary_value (four false) four_without_negative using 1
    norm_num

end Endpoint14.Examples
