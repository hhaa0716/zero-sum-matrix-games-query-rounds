import Endpoint14.Phase

/-! Block calibration, duplication of actions and their binary values.
All conclusions use the historical saddle-certificate definition. -/
namespace Endpoint14.Calibration

open HiddenPath Phase
open scoped BigOperators

def withUnits {I J : Type} (B : I → J → Entry) (g : ℕ) :
    I ⊕ Fin g → J ⊕ Fin g → Entry
  | .inl i, .inl j => B i j
  | .inr i, .inr j => if i = j then .pos else .zero
  | _, _ => .zero

private def withWeights {I : Type} [Fintype I] (p : Strategy I)
    (D : ℚ) (hD : 0 < D) (g : ℕ) : Strategy (I ⊕ Fin g) where
  weight := Sum.elim (fun i => p.weight i * (D / (D + g))) (fun _ => 1 / (D + g))
  nonneg := by
    rintro (i|i)
    · exact mul_nonneg (p.nonneg _) (by positivity)
    · change 0 ≤ 1 / (D + (g : ℚ))
      positivity
  total := by
    have h : D + (g : ℚ) ≠ 0 := ne_of_gt (by positivity)
    simp [Fintype.sum_sum_type, ← Finset.sum_mul, p.total]
    field_simp

private def onCore {I : Type} [Fintype I] (p : Strategy I) (g : ℕ) :
    Strategy (I ⊕ Fin g) where
  weight := Sum.elim p.weight (fun _ => 0)
  nonneg := by rintro (i|i); exact p.nonneg _; exact le_rfl
  total := by simpa [Fintype.sum_sum_type] using p.total

theorem unit_block_strong {I J : Type} [Fintype I] [Fintype J]
    (B : I → J → Entry) (D : ℚ) (hD : 0 < D) (g : ℕ)
    (hB : HasValue (fun i j => (B i j).pay) (1/D)) :
    HasValue (fun i j => (withUnits B g i j).pay) (1/(D+g)) := by
  obtain ⟨p,q,hp,hq⟩ := hB
  have hsum : 0 < D+(g:ℚ) := by positivity
  have scale : 0 ≤ D/(D+g) := (div_pos hD hsum).le
  have restore : 1/D * (D/(D+g)) = 1/(D+g) := by field_simp
  have unitPay (i j : Fin g) : (withUnits B g (.inr i) (.inr j)).pay =
      if i = j then 1 else 0 := by
    by_cases eq : i = j <;> simp [withUnits, eq, Entry.pay]
  refine ⟨withWeights p D hD g, withWeights q D hD g, ?_, ?_⟩
  · rintro (j|j)
    · rw [← restore]
      simpa [payoff, withWeights, withUnits, Entry.pay, Fintype.sum_sum_type,
        Finset.sum_mul, mul_right_comm] using mul_le_mul_of_nonneg_right (hp j) scale
    · classical
      simp only [withWeights, payoff, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, unitPay]
      simp [withUnits, Entry.pay, mul_ite]
  · rintro (i|i)
    · rw [← restore]
      simpa [payoff, withWeights, withUnits, Entry.pay, Fintype.sum_sum_type,
        Finset.sum_mul, mul_right_comm] using mul_le_mul_of_nonneg_right (hq i) scale
    · classical
      simp only [withWeights, payoff, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, unitPay]
      simp [withUnits, Entry.pay, mul_ite]

theorem unit_block_weak {I J : Type} [Fintype I] [Fintype J]
    (B : I → J → Entry) (g : ℕ)
    (hB : HasValue (fun i j => (B i j).pay) 0) :
    HasValue (fun i j => (withUnits B g i j).pay) 0 := by
  obtain ⟨p,q,hp,hq⟩ := hB
  refine ⟨onCore p g, onCore q g, ?_, ?_⟩
  · rintro (j|j)
    · simpa [onCore, payoff, withUnits, Fintype.sum_sum_type] using hp j
    · simp [onCore, payoff, withUnits, Fintype.sum_sum_type, Entry.pay]
  · rintro (i|i)
    · simpa [onCore, payoff, withUnits, Fintype.sum_sum_type] using hq i
    · simp [onCore, payoff, withUnits, Fintype.sum_sum_type, Entry.pay]

theorem binary_strong_and_weak {I J : Type} [Fintype I] [Fintype J]
    (lo hi : I → J → Entry) (D : ℚ) (hD : 0 < D) (g : ℕ)
    (hlo : HasValue (fun i j => (lo i j).pay) 0)
    (hhi : HasValue (fun i j => (hi i j).pay) (1/D)) :
    HasValue (binaryBoard (withUnits lo g)) (1/2) ∧
    HasValue (binaryBoard (withUnits hi g)) (1/2 + 1/(2*(D+g))) := by
  constructor
  · simpa using binary_value _ (unit_block_weak lo g hlo)
  · have hsum : D + (g : ℚ) ≠ 0 := ne_of_gt (by positivity)
    have e : (1 + 1 / (D + g)) / 2 = 1 / 2 + 1 / (2 * (D + g)) := by field_simp
    rw [← e]
    exact binary_value _ (unit_block_strong hi D hD g hhi)

end Endpoint14.Calibration
