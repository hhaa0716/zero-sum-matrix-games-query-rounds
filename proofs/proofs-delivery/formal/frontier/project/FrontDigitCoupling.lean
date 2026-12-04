import FrontDigitTrace
import FrontDigitBoard

/-! Concrete history coupling for the hidden-string boards, with no
assumptions on the choice of the adaptive query rule. -/
namespace Paper01.FrontDigitCoupling

open Adaptive FrontDigit
noncomputable section
variable {h l m : ℕ} {X : Type*}

abbrev realAt (rr : X → Rows h l) (rx : X → Fin (m^(l+1)))
    (bp : X → Option (Fin h)) (vw : X → Fin (l+1) → Fin m)
    (bit : Bool) (w : World h l m) (x : X) :=
  FrontDigitBoard.real bit (rr x) (rx x) (bp x) (vw x) (row w) (digit w)

abbrev simAt (rr : X → Rows h l) (rx : X → Fin (m^(l+1)))
    (bp : X → Option (Fin h)) (vw : X → Fin (l+1) → Fin m)
    (w : World h l m) (t : ℕ) (x : X) :=
  FrontDigitBoard.sim t (rr x) (rx x) (bp x) (vw x) (row w) (digit w)

section
variable (rr : X → Rows h l) (rx : X → Fin (m^(l+1)))
  (bp : X → Option (Fin h)) (vw : X → Fin (l+1) → Fin m)
include rr rx bp vw

private theorem visible {t u : ℕ} (ht : t < u) {w v : World h l m} (hf : key u w = key u v)
    (x : X) : simAt rr rx bp vw w t x = simAt rr rx bp vw v t x :=
  FrontDigitBoard.visible t u ht (rr x) (rx x) (bp x) (vw x)
    (row w) (digit w) (row v) (digit v) (key_row hf) (key_digit hf)

theorem sim_trace_visible (ask : Rule X ℚ) (u : ℕ) {w v : World h l m}
    (same : key u w = key u v) :
    run ask (simAt rr rx bp vw w) u = run ask (simAt rr rx bp vw v) u :=
  FrontDigitTrace.visible_run _ (fun _ _ htu _ _ hw x => visible rr rx bp vw htu hw x)
    ask u same

theorem couple (rounds B : ℕ) (hr : rounds ≤ h*(l+1)) (ask : Rule X ℚ) :
    ∃ bad : Finset (World h l m),
      (bad.card : ℝ) ≤ (Fintype.card (World h l m) : ℝ) * B *
        (1/(((m^(l+1):ℕ):ℝ)*m)) ∧
      ∀ w ∉ bad, ∀ bit, run (capped ask B) (fun _ x => realAt rr rx bp vw bit w x) rounds =
        run (capped ask B) (simAt rr rx bp vw w) rounds := by
  apply FrontDigitTrace.couple rr rx (fun x => FrontDigitBoard.witness (rr x) (bp x)) vw
    (realAt rr rx bp vw) (simAt rr rx bp vw)
    (fun _ _ htu _ _ hw x => visible rr rx bp vw htu hw x) _ rounds B hr ask
  intro t ht w x bit hb
  obtain ⟨p,j,hd,hr',hj,hx,hg⟩ := FrontDigitBoard.diff bit t ht (rr x) (rx x) (bp x) (vw x)
    (row w) (digit w) hb
  exact ⟨(p,j),hd,hr',hj,hx,hg⟩

end
#print axioms couple
end
end Paper01.FrontDigitCoupling
