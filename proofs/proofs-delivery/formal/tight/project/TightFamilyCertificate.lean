import FrontGame

/-! Certificates for the actual square rational matrices of the hidden-prefix family.
Their addressing and all candidate certificates are public. -/
namespace Paper01.TightFamilyCertificate
open Finset FrontEncoding FrontGame
noncomputable section
variable {h l m : ℕ}

theorem certificate_iff (hh : 0 < h) (b : Bool)
    (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) :
    (∃ q : Fin h → Fin (dimension h l m), ∀ i,
      (∑ t : Fin h, board b xr dig i (q t)) ≤ (h : ℚ)/2) ↔ b = false := by
  classical
  cases b with
  | false =>
    refine ⟨fun _ => rfl, fun _ => ⟨fun p => colIndex p (dig p), ?_⟩⟩
    intro i
    simp only [board, terminal_representative, FrontPay.pay, ← sum_div, sum_add_distrib,
      FrontPay.weak_sum hh, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, le_refl]
  | true =>
    refine ⟨?_, fun h => Bool.noConfusion h⟩
    rintro ⟨q,hq⟩
    let f := fun (r : FrontPay.RowLabel h l) (t : Fin h) =>
      FrontPay.signed true (some r) (colTag dig (q t))
    have row (r : FrontPay.RowLabel h l) : (∑ t : Fin h, f r t) ≤ 0 := by
      have hr := hq (rowIndex r (xr r))
      simp only [board, row_representative, FrontPay.pay, ← sum_div, sum_add_distrib,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hr
      dsimp [f]
      linarith
    have col (t : Fin h) : (∑ r : FrontPay.RowLabel h l, f r t) = 1/(h:ℚ) :=
      FrontPay.strong_sum _
    have neg := sum_nonpos (s := (univ : Finset (FrontPay.RowLabel h l))) fun r _ => row r
    rw [sum_comm] at neg
    simp only [col, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at neg
    have hp : 0 < (h:ℚ) := by exact_mod_cast hh
    exact (not_lt_of_ge neg (mul_pos hp (one_div_pos.mpr hp))).elim

theorem idle_pay (b : Bool) (c : Option (FrontPay.ColLabel h l)) :
    FrontPay.pay b none c = 1/2 := by
  cases c with
  | none => simp [FrontPay.pay, FrontPay.signed, FrontPay.base, FrontPay.hit]
  | some p =>
    obtain ⟨p,t⟩ := p
    cases t <;> simp [FrontPay.pay, FrontPay.signed, FrontPay.base, FrontPay.hit,
      FrontPay.gate]

theorem exceptional_card (b : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) :
    (univ.filter fun i => ∃ j, (1/2:ℚ) < board b xr dig i j).card ≤ FrontPay.count h l := by
  classical
  let all := (univ : Finset (FrontPay.RowLabel h l)).image fun r => rowIndex r (xr r)
  have incl : (univ.filter fun i => ∃ j, (1/2:ℚ) < board b xr dig i j) ⊆ all := by
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    cases ht : rowTag xr i with
    | none =>
      simp [board, ht, idle_pay] at hj
    | some r =>
      exact mem_image.mpr ⟨r, mem_univ _, ((rowTag_eq_iff xr i r).mp ht).symm⟩
  exact (card_le_card incl).trans (card_image_le.trans_eq (by
    simp [FrontPay.RowLabel, FrontPay.count]))

#print axioms certificate_iff
#print axioms exceptional_card
end
end Paper01.TightFamilyCertificate
