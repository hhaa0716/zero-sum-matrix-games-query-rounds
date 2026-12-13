import Q5Delay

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

theorem charge_short (hJ : 0<J) (hK : 0<K) (A : Grid n J)
    (F : ℕ → Path n K) (i : Label n) (u : Pause t a) (ok : Bool)
    (hz : 0≤z) (ww : 0≤w) (le : a<D) (fp : 0≤f) (y : ℝ) :
    let G := tally (board A) F i u.j (t+1)
    billed s D (board A) F i (stayWait u ok) w z -
      (billed s D (board A) F i (.wait u) w y + (s.drift w+shortCost s D f w)) ≤
    fee G s.P (feeCost D G w) ok -
      allowance G s.P (feeCost D G w) (batchLoss s.c (t+1-u.j)) f s.L := by
  intro G
  have risk := short_risk (x:=y) s hJ hK A F i u ok hz ww le
  have tax := short_tax s (board A) F i u ok
  have fund := reserve_return s (board A) F i u le fp
  have extra := mul_nonneg s.cp.le (Nat.cast_nonneg s.m)
  have margin := mul_nonneg ww (show 0 ≤ 64/(s.m:ℝ) by positivity)
  have low : feeCost D G w ≤ D*w := by
    unfold feeCost
    split;exact le_rfl;positivity
  have bound := mul_le_mul_of_nonneg_right low (shrink_pos f).le
  dsimp only at risk tax fund
  unfold billed Tuning.drift shortCost fee allowance
  rw [show Slot.base (Slot.wait u) = u.base from rfl]
  unfold G at bound ⊢
  cases ok <;> simp only [Bool.false_eq_true,if_false,if_true] at risk tax ⊢ <;>
    linarith only [risk,tax,fund,extra,margin,bound]

abbrev Later (v : Slot t a) (d : ℕ) :=
  {y : Slot (t+1) d // v.kept=true → y.kept=true}

theorem wait_step (hJ : 0<J) (hK : 0<K) (le : a<D)
    (F : ℕ → Path n K) (Z : ℕ → ℝ) (i : Label n) (u : Pause t a)
    (S : Grid n J → Prop) (w : Grid n J → ℝ) (ww : ∀ b,0≤w b) (z z' : ℝ)
    (pay : ∀ b,S b → ∀ j≤t,center (board b) (F j) = Z j)
    (pos : ∀ b,S b → 0≤z') (low : s.b≤f) (cap : f≤s.L)
    (steps : RoundBudget.star s.L + 1 < RoundBudget.star f + l) :
    On S (1+l) s.c (fun b => billed s D (board b) F i (.wait u) (w b) z +
      (s.drift (w b)+shortCost s D f (w b)))
      (fun b (y : Later (.wait u) (a+1)) => billed s D (board b) F i y.val (w b) z') := by
  let P := fun b : Grid n J => billed s D (board b) F i (.wait u) (w b) z +
    (s.drift (w b)+shortCost s D f (w b))
  have idle : On S 1 s.c P (fun b (_ : Unit) => P b) := On.pure () (fun _ _ => le_rfl)
  apply idle.bind
  intro _
  have work := reviewRange (Nat.cast_nonneg D) s.cp.le (s.bp.trans low) cap hJ hK i
    (Nat.lt_succ_of_le u.made) F Z S (fun b h j hj => pay b h j (Nat.le_of_lt_succ hj))
    w s.pp.le ww steps
  apply work.convert (fun ok => ⟨stayWait u ok,fun h => False.elim (Bool.false_ne_true h)⟩)
  intro b h ok
  exact charge_short s hJ hK b F i u ok (pos b h) (ww b) le (s.bl.le.trans low) z

#print axioms charge_short
#print axioms wait_step
end Timed
end
end Review

