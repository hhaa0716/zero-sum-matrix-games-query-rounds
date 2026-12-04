import FrontierPay
import FrontWord

/-! Exact evaluation of a row in terms of the part of the hidden word
used by that row. No values of later digits enter shell payoffs. -/
namespace Paper01.FrontDigitLocal
open scoped Classical
variable {h l m : ℕ}

noncomputable def localPay (bit : Bool) (r : FrontPay.RowLabel h l) (b : Option (Fin h))
    (v : FrontWord.Word l m) (dig : Fin h → FrontWord.Word l m) : ℚ :=
  (1 + match r, b with
       | .inl g, some p =>
         FrontPay.base (some (.inl g : FrontPay.RowLabel h l)) -
           (if g.val = p.val ∧ v 0 = dig p 0 then 1 else 0) +
           (if g.val = p.val+1 ∧ (bit = true ∨ g.val < h) ∧ (∀ j, v j = dig p j)
            then 1 else 0)
       | .inr (q,a), some p => if q=p ∧ FrontWord.Shell v (dig p) a then 1 else 0
       | _, none => FrontPay.base (some r)) / 2

theorem inactive (bit : Bool) (c : Option (FrontPay.ColLabel h l)) :
    FrontPay.pay bit (none : Option (FrontPay.RowLabel h l)) c = 1/2 := by
  rcases c with _ | ⟨p,a⟩
  · simp [FrontPay.pay,FrontPay.signed,FrontPay.base,FrontPay.hit]
  · cases a <;> simp [FrontPay.pay,FrontPay.signed,FrontPay.base,FrontPay.hit,FrontPay.gate]

theorem evaluate (bit : Bool) (r : FrontPay.RowLabel h l) (b : Option (Fin h))
    (v : FrontWord.Word l m) (dig : Fin h → FrontWord.Word l m) :
    FrontPay.pay bit (some r) (FrontWord.tag b v dig) = localPay bit r b v dig := by
  classical
  cases b with
  | none => cases r <;> rfl
  | some p =>
    cases ht : FrontWord.tag (some p) v dig with
    | none =>
      have hn := (FrontWord.tag_none_iff v dig p).mp ht
      have hall : ¬∀ j, v j = dig p j := fun h => hn (h 0)
      cases r with
      | inl g => simp [localPay,FrontPay.pay,FrontPay.signed,hn,hall]
      | inr qa =>
        rcases qa with ⟨q,a⟩
        have ns : ¬FrontWord.Shell v (dig p) a := fun hs => hn (hs.1 0 (Nat.zero_le _))
        simp [localPay,FrontPay.pay,FrontPay.signed,FrontPay.base,FrontPay.hit,ns]
    | some ct =>
      obtain ⟨q,t⟩ := ct
      obtain ⟨hp,h0⟩ := (FrontWord.tag_head_iff (some p) v dig q).mp ⟨_,ht⟩
      cases hp
      cases t with
      | none =>
        have hall := ((FrontWord.tag_terminal_iff (some p) v dig p).mp ht).2
        cases r with
        | inl g =>
          simp [localPay,FrontPay.pay,FrontPay.signed,FrontPay.gate,FrontPay.hit,
            hall,Fin.ext_iff,ite_and]
          split_ifs <;> simp_all
          omega
        | inr qa =>
          rcases qa with ⟨q,a⟩
          have ns : ¬FrontWord.Shell v (dig p) a := fun hs => hs.2 (hall _)
          simp [localPay,FrontPay.pay,FrontPay.signed,FrontPay.base,FrontPay.hit,
            FrontPay.gate,ns]
      | some j =>
        have hs := ((FrontWord.tag_shell_iff _ _ _ p j).mp ht).2
        have nh : ¬∀ i, v i = dig p i := fun hall => hs.2 (hall _)
        cases r with
        | inl g =>
          simp only [localPay,FrontPay.pay,FrontPay.signed,nh,and_false,ite_false,
            add_zero,FrontPay.hit,h0, and_true]
          simp [Fin.ext_iff]
        | inr qa =>
          rcases qa with ⟨q,a⟩
          have he : FrontWord.Shell v (dig p) a ↔ a=j := by
            constructor
            · intro ha
              have htag := (FrontWord.tag_shell_iff (some p) v dig p a).mpr ⟨rfl,ha⟩
              simpa [ht] using htag.symm
            · rintro rfl; exact hs
          simp [localPay,FrontPay.pay,FrontPay.signed,FrontPay.base,FrontPay.hit,he]

end Paper01.FrontDigitLocal
