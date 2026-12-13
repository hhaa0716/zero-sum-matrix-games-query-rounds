import Q5Wait

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

variable {D ℓ l j a : ℕ} {f w z x y H : ℝ} 
namespace Timed

variable (s : Tuning T)
def nextReady (v : Meter t) (x : {y : ℝ // y≤2}) : Slot (t+1) (a+1) :=
  if h : 1<x.val then .wait ⟨v.start,t+1,x.val,Nat.lt_succ_of_le v.le,le_rfl,h,x.property,
    by omega⟩
  else .ready ⟨false,v.start,x.val,Nat.le_succ_of_le v.le,le_of_not_gt h⟩

theorem reserved (D : ℕ) (A : Board n) (F : ℕ → Path n K) (i : Label n) (t : ℕ) :
    reserve s D*t*mark (i∈hot t A F) ≤ reserve s D*(t+1:ℕ)*mark (i∈hot (t+1) A F) :=
  mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ t)) (reserve_nn s))
    (mark_mono (hot_inc (t:=t) A F i)) (mark_nn _) (mul_nonneg (reserve_nn s) (Nat.cast_nonneg _))

theorem short_nn (D : ℕ) (fp : 0≤f) (ww : 0≤w) : 0≤shortCost s D f w := by
  have := s.cp;have := shrink_pos f
  unfold shortCost;positivity

theorem fresh (D : ℕ) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) (x : {y : ℝ // y≤2}) (nv : v.kept=false) (w z : ℝ) :
    billed s D A F i (nextReady (a:=a) v x) w z ≤
      s.trial A F i v w x.val - reserve s D*t*mark (i∈hot t A F) := by
  let u := nextReady (a:=a) v x
  have bs : u.base.start=v.start := by unfold u nextReady;split <;> rfl
  have bk : u.base.kept=v.kept := by rw [nv];unfold u nextReady;split <;> rfl
  have tax := s.roll v u.base bs bk (hot_inc (t:=t) A F i)
  have risk : Slot.risk s.d A F i u z =
      excess s.d (tally A F i 0 v.start) (tally A F i v.start (t+1)) x.val 0 false := by
    unfold u nextReady
    split
    · norm_num [Slot.risk,waitRisk,excess,tally]
    simp [Slot.risk,backup,excess]
  change billed s D A F i u w z ≤ _
  rw [billed,risk,Tuning.trial]
  linarith only [tax,reserved s D A F i t,mul_nonneg s.pp.le (shrink_pos s.L).le]

theorem ready_step (hJ : 0<J) (hK : 0<K) (D l : ℕ)
    (F : ℕ → Path n K) (Z : ℕ → ℝ) (i : Label n) (u : Meter t)
    (S : Grid n J → Prop) (w : Grid n J → ℝ) (ww : ∀ b,0≤w b) (z z' : ℝ)
    (pay : ∀ b,S b → ∀ j≤t,center (board b) (F j) = Z j)
    (safe : ∀ b,S b → u.kept=true → dev (board b) (F t) i ≤ z'-z)
    (fp : 0≤f) :
    On S (1+l) s.c (fun b => billed s D (board b) F i (.ready u : Slot t a) (w b) z +
      (s.drift (w b)+shortCost s D f (w b)))
      (fun b (y : Later (.ready u : Slot t a) (a+1)) => billed s D (board b) F i y.val (w b) z') := by
  by_cases act : u.kept=true
  · let v : Meter (t+1) := ⟨true,u.start,0,Nat.le_succ_of_le u.le,zero_le_one⟩
    apply On.pure ⟨.ready v,fun _ => rfl⟩
    intro b h
    have bd : finalRisk (tally (board b) F i 0 (t+1)) z' ≤
        finalRisk (tally (board b) F i 0 t) z := by
      rw [tally_next _ _ _ (Nat.zero_le t)]
      exact max_le_max le_rfl (by linarith [safe b h act])
    have tax := s.roll u v rfl act.symm (hot_inc (t:=t) (board b) F i)
    dsimp only [billed,Slot.risk,Slot.base]
    rw [if_pos act,if_pos (show v.kept=true from rfl)]
    linarith only [tax,reserved s D (board b) F i t,short_nn s D fp (ww b),s.idle _ (ww b),
      mul_le_mul_of_nonneg_left bd (ww b)]
  have nf : u.kept=false := Bool.eq_false_iff.mpr act
  let fee₀ := fun b : Grid n J => reserve s D*t*mark (i∈hot t (board b) F)
  let pre := fun b => billed s D (board b) F i (.ready u : Slot t a) (w b) z +
    (s.drift (w b)+shortCost s D f (w b))
  have p : On S 1 s.c pre (fun b (x : {v : ℝ // v≤2}) =>
      s.trial (board b) F i u (w b) x.val - fee₀ b) := by
    apply (s.pilot hJ hK i u nf F Z S pay w ww z).convert id
    intro b _ x
    simp only [pre,billed,Slot.risk,Slot.base,Tuning.price,fee₀,nf,Bool.false_eq_true,if_false,id_eq]
    linarith only [short_nn s D fp (ww b)]
  apply p.bind
  intro x
  apply On.pure ⟨nextReady u x,fun y => (act y).elim⟩
  exact fun b _ => fresh s D _ _ _ _ _ nf _ _

#print axioms ready_step
end Timed
end
end Review

