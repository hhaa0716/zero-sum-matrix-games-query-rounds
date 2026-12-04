import FrontierPay

/-! All entries of the hidden boards lie on the common mesh of denominator
`2*h`, independently of the alphabet size and of the number of shells. -/
namespace Paper01.FrontBitBlocks
noncomputable section

def ones (d : ℕ) (q : ℚ) : ℕ := ⌊(d : ℚ)*q⌋₊

private def hitInt {h l : ℕ} (r : Option (FrontPay.RowLabel h l))
    (a : FrontPay.RowLabel h l) : ℤ := if r = some a then 1 else 0

private theorem cast_hit {h l : ℕ} (r : Option (FrontPay.RowLabel h l))
    (a : FrontPay.RowLabel h l) : (hitInt r a : ℚ) = FrontPay.hit r a := by
  by_cases h : r = some a <;> simp [hitInt, FrontPay.hit, h]

private theorem integral {h l : ℕ} (hh : 0 < h) (bit : Bool)
    (r : Option (FrontPay.RowLabel h l)) (c : Option (FrontPay.ColLabel h l)) :
    ∃ z : ℤ, ((2*h : ℕ) : ℚ)*FrontPay.pay bit r c = (z:ℚ) := by
  have hq : (h:ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have core (b : ℤ) :
      ((2*h : ℕ) : ℚ) * ((1 + (FrontPay.base r + b))/2)
        = ((h + hitInt r (.inl 0) + (h:ℤ)*b : ℤ) : ℚ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_mul,
      cast_hit, FrontPay.base]
    field_simp
    ring
  suffices H : ∃ b : ℤ, FrontPay.pay bit r c = (1+(FrontPay.base r+b))/2 by
    obtain ⟨b,hb⟩ := H
    rw [hb]
    exact ⟨_,core b⟩
  rcases c with _ | ⟨p,t⟩
  · exact ⟨0,by simp [FrontPay.pay,FrontPay.signed]⟩
  cases t with
  | some j =>
    refine ⟨-hitInt r (.inl p.castSucc) + hitInt r (.inr (p,j)), ?_⟩
    simp only [Int.cast_add, Int.cast_neg, cast_hit, FrontPay.pay, FrontPay.signed,
      sub_eq_add_neg, add_assoc]
  | none =>
    by_cases hg : bit = true ∨ p.succ.val < h
    · refine ⟨-hitInt r (.inl p.castSucc) + hitInt r (.inl p.succ), ?_⟩
      simp only [Int.cast_add, Int.cast_neg, cast_hit, FrontPay.pay, FrontPay.signed,
        FrontPay.gate, if_pos hg, sub_eq_add_neg, add_assoc]
    · refine ⟨-hitInt r (.inl p.castSucc), ?_⟩
      simp only [Int.cast_neg, cast_hit, FrontPay.pay, FrontPay.signed, FrontPay.gate,
        if_neg hg, add_zero, sub_eq_add_neg]

theorem grid {h l : ℕ} (hh : 0 < h) (bit : Bool)
    (r : Option (FrontPay.RowLabel h l)) (c : Option (FrontPay.ColLabel h l)) :
    (ones (2*h) (FrontPay.pay bit r c) : ℚ) = ((2*h:ℕ):ℚ)*FrontPay.pay bit r c ∧
      ones (2*h) (FrontPay.pay bit r c) ≤ 2*h := by
  have qb := FrontPay.unit hh bit r c
  obtain ⟨z,hz⟩ := integral hh bit r c
  have hn : 0 ≤ z := by
    have : (0:ℚ) ≤ z := hz ▸ mul_nonneg (by positivity) qb.1
    exact_mod_cast this
  lift z to ℕ using hn
  simp only [Int.cast_natCast] at hz
  have ho : ones (2*h) (FrontPay.pay bit r c) = z := by
    unfold ones
    rw [hz, Nat.floor_natCast]
  rw [ho]
  refine ⟨hz.symm, ?_⟩
  have bound : (z:ℚ) ≤ ((2*h:ℕ):ℚ) := by
    simpa only [mul_one,hz] using mul_le_mul_of_nonneg_left qb.2 (Nat.cast_nonneg (2*h))
  exact_mod_cast bound

end
end Paper01.FrontBitBlocks
