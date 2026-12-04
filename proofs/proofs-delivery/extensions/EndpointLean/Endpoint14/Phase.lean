import HiddenPathValues

/-! The public two-phase representation in Appendix I.14, using the
strategies and saddle certificates of the original finite game model. -/

namespace Endpoint14.Phase

open HiddenPath
open scoped BigOperators

inductive Entry where
  | neg | zero | pos
  deriving DecidableEq

def Entry.pay : Entry → ℚ
  | .neg => -1
  | .zero => 0
  | .pos => 1

def bit : Entry → Bool → Bool → ℚ
  | .neg, _, _ => 0
  | .zero, u, v => if u = v then 1 else 0
  | .pos, _, _ => 1

def binaryBoard {I J : Type} (B : I → J → Entry) (i : I × Bool) (j : J × Bool) : ℚ :=
  bit (B i.1 j.1) i.2 j.2

theorem binary_board_entries {I J : Type} (B : I → J → Entry) (i : I × Bool) (j : J × Bool) :
    binaryBoard B i j = 0 ∨ binaryBoard B i j = 1 := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  cases h : B i j <;> cases u <;> cases v <;> simp [binaryBoard, h, bit]

theorem symmetric (e : Entry) (a b : Bool) : bit e a b = bit e b a := by
  cases e <;> cases a <;> cases b <;> rfl

theorem sum_phases (e : Entry) (c : Bool) :
    (∑ r : Bool, bit e r c) = 1 + e.pay := by
  cases e <;> cases c <;> norm_num [Fintype.sum_bool, bit, Entry.pay]

def splitStrategy {I : Type} [Fintype I] (p : Strategy I) : Strategy (I × Bool) where
  weight i := p.weight i.1 / 2
  nonneg i := div_nonneg (p.nonneg _) (by norm_num)
  total := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : I, p.weight i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_bool]
        ring
      _ = 1 := p.total

theorem split_payoff {I : Type} [Fintype I] (p : Strategy I) (f : I → Entry) (c : Bool) :
    payoff (splitStrategy p) (fun i => bit (f i.1) i.2 c) =
      (1 + payoff p (fun i => (f i).pay)) / 2 := by
  unfold payoff
  simp only [splitStrategy, Fintype.sum_prod_type, ← Finset.mul_sum, sum_phases]
  have h (i : I) : p.weight i / 2 * (1 + (f i).pay) =
      (p.weight i + p.weight i * (f i).pay) / 2 := by ring
  simp only [h, ← Finset.sum_div, Finset.sum_add_distrib, p.total]

/-- Uniformly split both witnesses. The target is a certificate on the
actual binary array against every pure action, so the historical
`HiddenPath.real_saddle_of_hasValue` also covers all real mixed opponents. -/
theorem binary_value {I J : Type} [Fintype I] [Fintype J]
    (B : I → J → Entry) {v : ℚ} (hv : HasValue (fun i j => (B i j).pay) v) :
    HasValue (binaryBoard B) ((1+v)/2) := by
  obtain ⟨p,q,hp,hq⟩ := hv
  refine ⟨splitStrategy p, splitStrategy q, ?_, ?_⟩
  · rintro ⟨j,c⟩
    change (1 + v) / 2 ≤ payoff (splitStrategy p) (fun i => bit (B i.1 j) i.2 c)
    rw [split_payoff p (fun i => B i j) c]
    linarith [hp j]
  · rintro ⟨i,r⟩
    change payoff (splitStrategy q) (fun j => bit (B i j.1) r j.2) ≤ (1+v)/2
    simp_rw [symmetric _ r]
    rw [split_payoff q (B i) r]
    linarith [hq i]

/-- The number of actual bit changes in a physical column is exactly
the number of nonzero entries in the corresponding signed column. -/
theorem column_flips {I J : Type} [Fintype I] (B : I → J → Entry) (j : J) (c : Bool) :
    (∑ i : I × Bool, if binaryBoard B i (j,c) ≠ bit .zero i.2 c then 1 else 0) =
      ∑ i : I, if B i j ≠ .zero then 1 else (0 : ℕ) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  cases h : B i j <;> cases c <;> simp [binaryBoard, bit, h]

end Endpoint14.Phase
