import FrontDigitLocal
import FrontGame
import FrontBitPay

/-! Decoding a prefix from columns of the publicly grouped hard family.
All decoder definitions are functions of a public vector of payoffs. -/
namespace Paper01.TightPrefixRead
open FrontEncoding Finset
open scoped Classical
noncomputable section
variable {h l m : ℕ}

abbrev Col (h l m : ℕ) := Fin (dimension h l m) → ℚ

/-- Double the group total above the public background 1/2. -/
def signal (c : Col h l m) (r : FrontPay.RowLabel h l) : ℚ :=
  2 * ∑ x : Fin (m^(l+1)), (c (rowIndex r x) - 1/2)

abbrev observed (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (p : Fin h) (w : Word l m) : Col h l m :=
  fun i => FrontGame.board bit xr dig i (colIndex p w)

theorem signal_eq (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (p : Fin h) (w : Word l m) (r : FrontPay.RowLabel h l) :
    signal (observed bit xr dig p w) r =
    2 * (FrontDigitLocal.localPay bit r (some p) w dig - 1/2) := by
  unfold signal
  congr 1
  rw [Finset.sum_eq_single (xr r)]
  · simp [observed,FrontGame.board,FrontGame.row_representative,FrontGame.colTag,
      FrontDigitLocal.evaluate]
  · intro x _ hx
    simp [observed,FrontGame.board,FrontGame.rowTag,Ne.symm hx,FrontDigitLocal.inactive]
  · simp

def headHit (p : Fin h) (c : Col h l m) : Prop :=
  signal c (.inl p.castSucc) < FrontPay.base (some (.inl p.castSucc : FrontPay.RowLabel h l))

def shellHit (p : Fin h) (a : Fin l) (c : Col h l m) : Prop :=
  0 < signal c (.inr (p,a))

theorem head_iff (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (p : Fin h) (w : Word l m) :
    headHit p (observed bit xr dig p w) ↔ w 0 = dig p 0 := by
  rw [headHit, signal_eq]
  by_cases e : w 0 = dig p 0
  all_goals simp [FrontDigitLocal.localPay,e]; linarith

theorem shell_iff (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (p : Fin h) (w : Word l m) (a : Fin l) :
    shellHit p a (observed bit xr dig p w) ↔ FrontWord.Shell w (dig p) a := by
  rw [shellHit, signal_eq]
  by_cases e : FrontWord.Shell w (dig p) a
  all_goals simp [FrontDigitLocal.localPay,e] <;> norm_num

def prefixHit (p : Fin h) (t : ℕ) (c : Col h l m) : Prop :=
  headHit p c ∧ ∀ a : Fin l, a.val+1 < t → ¬ shellHit p a c

theorem prefix_iff (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (p : Fin h) (w : Word l m) {t : ℕ} (ht : 0<t) :
    prefixHit p t (observed bit xr dig p w) ↔
      ∀ j : Fin (l+1), j.val<t → w j = dig p j := by
  rw [prefixHit,head_iff]
  simp_rw [shell_iff]
  constructor
  · rintro ⟨head,hs⟩
    suffices H : ∀ k : ℕ, ∀ j : Fin (l+1), j.val=k → k<t → w j=dig p j from
      fun j hj => H j.val j rfl hj
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj ht'
      cases k with
      | zero => simpa [Fin.ext (b:=0) hj] using head
      | succ d =>
        have hd : d<l := by have := j.isLt; omega
        let a : Fin l := ⟨d,hd⟩
        have eq : a.succ=j := Fin.ext hj.symm
        by_contra hdiff
        apply hs a ht'
        refine ⟨fun i hi => ih i.val (by change i.val ≤ d at hi; omega) i rfl
          (by change i.val ≤ d at hi; omega), ?_⟩
        rwa [eq]
  · intro H
    exact ⟨H 0 ht, fun a ha hs => hs.2 (H a.succ ha)⟩

def strong (c : Col h l m) : Prop :=
  FrontPay.base (some (.inl (Fin.last h) : FrontPay.RowLabel h l)) <
    signal c (.inl (Fin.last h))

theorem terminal_iff (bit : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1)))
    (dig : Fin h → Word l m) (p : Fin h) (hp : p.val+1=h) :
    strong (observed bit xr dig p (dig p)) ↔ bit=true := by
  rw [strong, signal_eq]
  have e : h≠p.val := by omega
  cases bit <;> simp [FrontDigitLocal.localPay,hp,e] <;> linarith

/-- A full rational column is visible in a single full binary column,
through the public block partition. -/
def decoded {n d : ℕ} (c : Fin (n*d) → ℚ) : Fin n → ℚ :=
  fun i => (∑ a : Fin d, c (FrontBitPay.idx i a)) / d

theorem decoded_eq {n d : ℕ} (hd : 0<d) {A : ValueQueryModel.MatrixInput n}
    {B : ValueQueryModel.MatrixInput (n*d)} (reg : FrontBitPay.Regular A B)
    (j : Fin n) (b : Fin d) :
    decoded (fun i => B i (FrontBitPay.idx j b)) = fun i => A i j := by
  funext i
  unfold decoded
  rw [reg.col_sum]
  field_simp

#print axioms prefix_iff
#print axioms terminal_iff
#print axioms decoded_eq
end
end Paper01.TightPrefixRead
