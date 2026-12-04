import FrontGame
import FrontDigitCoupling
import FrontMainCore

/-! The actual finite family realizes the two certificates and simulated-history
coupling in the same coordinates and square input dimension. -/
namespace Paper01.FrontWitness
open FrontEncoding FrontDigit
open Paper01.ValueQueryModel Paper01.PathCollision
noncomputable section

theorem hard (h l m R : ℕ) (hh : 0<h) (hm : 2≤m)
    (hr : R ≤ h*(l+1)) : FrontMainCore.Hard h (l+1) m R := by
  classical
  let : NeZero m := ⟨by omega⟩
  let n := dimension h l m
  let W := FrontDigit.World h l m
  let A (b : Bool) (w : W) : MatrixInput n :=
    FrontGame.board b (row w) (digit w)
  refine ⟨W, inferInstance, inferInstance, A, ?_, ?_, ?_⟩
  · exact fun b w i j => FrontGame.unit hh b (row w) (digit w) i j
  · intro w
    have hs := FrontGame.separation hh (row w) (digit w)
    have hc : (FrontPay.count h l : ℝ) = (h:ℝ)*(l+1)+1 := by
      unfold FrontPay.count
      push_cast
      ring
    rw [hc] at hs
    simpa only [FrontTransfer.val, A, Nat.cast_add, Nat.cast_one] using hs
  · intro B ask
    let rr (q : Cell n) := (rowCode h l m q.1).1
    let rx (q : Cell n) := (rowCode h l m q.1).2
    let bp (q : Cell n) := colBlock h l m q.2
    let vw (q : Cell n) := wordAt h l m q.2
    obtain ⟨bad, size, agrees⟩ := FrontDigitCoupling.couple rr rx bp vw R B hr ask
    refine ⟨bad, ?_, ?_⟩
    · simpa only [Nat.cast_pow] using size
    · intro w hw
      exact (agrees w hw false).trans (agrees w hw true).symm

#print axioms hard
end
end Paper01.FrontWitness
