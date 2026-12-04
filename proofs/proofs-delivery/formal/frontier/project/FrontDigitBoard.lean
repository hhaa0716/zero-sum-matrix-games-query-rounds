import FrontWorld
import FrontDigitLocal

/-! Chronological simulation of the concatenated column-word segments.
On the stage assigned to a row, its hidden address and its letter are
revealed after the batch has been chosen. Later rows are answered at the
common background level. Each discrepant query identifies a specific
unseen row address and a specific unseen letter. -/
namespace Paper01.FrontDigitBoard
open FrontDigitLocal
open scoped Classical
noncomputable section
variable {h l m M : ℕ}

abbrev roleTime (r : FrontPay.RowLabel h l) := FrontDigit.roleTime r
abbrev digitTime (p : Fin h) (j : Fin (l+1)) := FrontDigit.digitTime (p,j)

def real (bit : Bool) (r : FrontPay.RowLabel h l) (x : Fin M)
    (b : Option (Fin h)) (v : FrontWord.Word l m)
    (xr : FrontPay.RowLabel h l → Fin M) (dig : Fin h → FrontWord.Word l m) : ℚ :=
  FrontPay.pay bit (if xr r = x then some r else none) (FrontWord.tag b v dig)

def sim (t : ℕ) (r : FrontPay.RowLabel h l) (x : Fin M)
    (b : Option (Fin h)) (v : FrontWord.Word l m)
    (xr : FrontPay.RowLabel h l → Fin M) (dig : Fin h → FrontWord.Word l m) : ℚ :=
  if roleTime r ≤ t then real false r x b v xr dig else 1/2

/-- The single letter guessed by an address is fixed by its public row
role and column block, independent of the answers and hidden coordinates. -/
def witness (r : FrontPay.RowLabel h l) (b : Option (Fin h)) : Option (Fin h × Fin (l+1)) :=
  match r, b with
  | .inl g, some p => if g.val = p.val then some (p,0)
      else if g.val = p.val+1 then some (p, Fin.last l) else none
  | .inr (q,a), some p => if q=p then some (p,a.castSucc) else none
  | _, none => none

private theorem visible_active (u : ℕ) (r : FrontPay.RowLabel h l) (b : Option (Fin h))
    (v : FrontWord.Word l m) (dig dig' : Fin h → FrontWord.Word l m)
    (hr : roleTime r < u)
    (hdig : ∀ p j, digitTime p j < u → dig p j = dig' p j) :
    localPay false r b v dig = localPay false r b v dig' := by
  cases b with
  | none => cases r <;> rfl
  | some p =>
    cases r with
    | inl g =>
      change g.val*(l+1) < u at hr
      have head : (g.val=p.val ∧ v 0 = dig p 0) ↔
          (g.val=p.val ∧ v 0 = dig' p 0) := by
        apply and_congr_right
        intro he
        rw [hdig p 0 (by simpa [digitTime,FrontDigit.digitTime,he] using hr)]
      have tail : (g.val=p.val+1 ∧ (false=true ∨ g.val<h) ∧ ∀ j, v j = dig p j) ↔
          (g.val=p.val+1 ∧ (false=true ∨ g.val<h) ∧ ∀ j, v j = dig' p j) := by
        apply and_congr_right
        intro he
        apply and_congr_right
        intro _
        apply forall_congr'
        intro j
        rw [hdig p j (by
          rw [he,Nat.add_mul,one_mul] at hr
          change p.val*(l+1)+j.val < u
          have hj := j.isLt
          omega)]
      simp only [localPay,head,tail]
    | inr z =>
      rcases z with ⟨q,a⟩
      change q.val*(l+1)+a.val+1 < u at hr
      have eqv : (q=p ∧ FrontWord.Shell v (dig p) a) ↔
          (q=p ∧ FrontWord.Shell v (dig' p) a) := by
        apply and_congr_right
        rintro rfl
        unfold FrontWord.Shell
        apply and_congr
        · apply forall_congr'
          intro j
          apply imp_congr_right
          intro hj
          rw [hdig q j (by change q.val*(l+1)+j.val < u; omega)]
        · rw [hdig q a.succ (by simpa [digitTime, FrontDigit.digitTime, Nat.add_assoc] using hr)]
      simp only [localPay,eqv]

theorem visible (t u : ℕ) (ht : t<u) (r : FrontPay.RowLabel h l) (x : Fin M)
    (b : Option (Fin h)) (v : FrontWord.Word l m)
    (xr : FrontPay.RowLabel h l → Fin M) (dig : Fin h → FrontWord.Word l m)
    (xr' : FrontPay.RowLabel h l → Fin M) (dig' : Fin h → FrontWord.Word l m)
    (hrow : ∀ r, roleTime r<u → xr r=xr' r)
    (hdig : ∀ p j, digitTime p j<u → dig p j=dig' p j) :
    sim t r x b v xr dig = sim t r x b v xr' dig' := by
  by_cases hr : roleTime r ≤ t
  · simp only [sim,hr,if_true,real,hrow r (lt_of_le_of_lt hr ht)]
    by_cases hx : xr' r=x
    · simp only [hx,if_true,evaluate]
      exact visible_active u r b v dig dig' (lt_of_le_of_lt hr ht) hdig
    · simp only [hx,if_false,inactive]
  · simp only [sim,hr,if_false]

private theorem early_bit (bit : Bool) (r : FrontPay.RowLabel h l) (b : Option (Fin h))
    (v : FrontWord.Word l m) (dig : Fin h → FrontWord.Word l m)
    (hr : roleTime r < h*(l+1)) :
    localPay bit r b v dig = localPay false r b v dig := by
  cases b with
  | none => cases r <;> rfl
  | some p =>
    cases r with
    | inr z => cases z; rfl
    | inl g =>
      change g.val*(l+1)<h*(l+1) at hr
      have hg : g.val<h := by
        by_contra! hn
        exact (not_lt_of_ge (Nat.mul_le_mul_right (l+1) hn)) hr
      simp [localPay,hg]

private theorem future_witness (bit : Bool) (t : ℕ) (r : FrontPay.RowLabel h l)
    (b : Option (Fin h)) (v : FrontWord.Word l m) (dig : Fin h → FrontWord.Word l m)
    (hr : t<roleTime r) (hne : localPay bit r b v dig ≠ 1/2) :
    ∃ p j, witness r b = some (p,j) ∧ t≤digitTime p j ∧ dig p j=v j := by
  cases r with
  | inl g =>
    change t < g.val*(l+1) at hr
    have gn : g ≠ 0 := by rintro rfl; simp at hr
    have base : FrontPay.base (some (.inl g : FrontPay.RowLabel h l)) = 0 := by
      simp [FrontPay.base,FrontPay.hit,gn]
    cases b with
    | none => simp [localPay,base] at hne
    | some p =>
      by_cases own : g.val=p.val
      · have prev : g.val≠p.val+1 := by omega
        have match0 : v 0=dig p 0 := by
          by_contra hno
          exact hne (by simp [localPay,base,prev,hno])
        refine ⟨p,0,by simp [witness,own],?_,match0.symm⟩
        simpa [digitTime, FrontDigit.digitTime,own] using hr.le
      · by_cases prev : g.val=p.val+1
        · have all : ∀ j, v j=dig p j := by
            by_contra hno
            exact hne (by simp [localPay,base,own,hno])
          refine ⟨p,Fin.last l,by simp [witness,prev],?_,(all _).symm⟩
          rw [prev,Nat.add_mul,one_mul] at hr
          change t ≤ p.val*(l+1)+l
          omega
        · exact False.elim (hne (by simp [localPay,base,own,prev]))
  | inr z =>
    rcases z with ⟨q,a⟩
    cases b with
    | none => simp [localPay,FrontPay.base,FrontPay.hit] at hne
    | some p =>
      have cond : q=p ∧ FrontWord.Shell v (dig p) a := by
        by_contra hn
        exact hne (by simp [localPay,hn])
      rcases cond with ⟨rfl,hs⟩
      refine ⟨q,a.castSucc,by simp [witness],?_,(hs.1 a.castSucc (by simp)).symm⟩
      change t < q.val*(l+1)+a.val+1 at hr
      change t ≤ q.val*(l+1)+a.val
      omega

theorem diff (bit : Bool) (t : ℕ) (ht : t<h*(l+1)) (r : FrontPay.RowLabel h l) (x : Fin M)
    (b : Option (Fin h)) (v : FrontWord.Word l m)
    (xr : FrontPay.RowLabel h l → Fin M) (dig : Fin h → FrontWord.Word l m)
    (hne : real bit r x b v xr dig ≠ sim t r x b v xr dig) :
    ∃ p j, witness r b = some (p,j) ∧ t<roleTime r ∧ t≤digitTime p j ∧
      xr r=x ∧ dig p j=v j := by
  have hx : xr r=x := by
    by_contra hn
    apply hne
    simp [sim,real,hn,inactive]
  have htime : t<roleTime r := by
    by_contra! hr
    apply hne
    simp only [sim,hr,if_true,real,hx,evaluate]
    exact early_bit bit r b v dig (lt_of_le_of_lt hr ht)
  have hn : localPay bit r b v dig ≠ 1/2 := by
    simpa [sim,not_le.mpr htime,real,hx,evaluate] using hne
  obtain ⟨p,j,hw,hd,he⟩ := future_witness bit t r b v dig htime hn
  exact ⟨p,j,hw,htime,hd,hx,he⟩

end
end Paper01.FrontDigitBoard
