import FrontDigitCoupling

/-! Public per-address postprocessing of a hidden-board answer preserves
both simulated visibility and the same per-query collision estimate. -/
namespace Paper01.FrontBitCell

open Adaptive FrontDigit FrontDigitCoupling
noncomputable section
variable {h l m : ℕ} {X : Type*}
variable (rr : X → Rows h l) (rx : X → Fin (m^(l+1)))
  (bp : X → Option (Fin h)) (vw : X → Fin (l+1) → Fin m) (eval : X → ℚ → ℚ)

abbrev realAnswer (bit : Bool) (w : World h l m) (x : X) :=
  eval x (realAt rr rx bp vw bit w x)

abbrev simAnswer (w : World h l m) (t : ℕ) (x : X) :=
  eval x (simAt rr rx bp vw w t x)

include rr rx bp vw eval

private theorem visible {t u : ℕ} (ht : t < u) {w v : World h l m}
    (hf : key u w = key u v) (x : X) :
    simAnswer rr rx bp vw eval w t x = simAnswer rr rx bp vw eval v t x :=
  congrArg (eval x) (FrontDigitBoard.visible t u ht (rr x) (rx x) (bp x) (vw x)
    (row w) (digit w) (row v) (digit v) (key_row hf) (key_digit hf))

theorem sim_trace_visible (ask : Rule X ℚ) (u : ℕ) {w v : World h l m}
    (same : key u w = key u v) :
    run ask (simAnswer rr rx bp vw eval w) u = run ask (simAnswer rr rx bp vw eval v) u :=
  FrontDigitTrace.visible_run _ (fun _ _ htu _ _ hw x => visible rr rx bp vw eval htu hw x)
    ask u same

theorem couple (rounds B : ℕ) (hr : rounds ≤ h*(l+1)) (ask : Rule X ℚ) :
    ∃ bad : Finset (World h l m),
      (bad.card : ℝ) ≤ (Fintype.card (World h l m) : ℝ) * B *
        (1 / (((m^(l+1):ℕ):ℝ)*m)) ∧
      ∀ w ∉ bad, ∀ bit,
        run (capped ask B) (fun _ x => realAnswer rr rx bp vw eval bit w x) rounds =
          run (capped ask B) (simAnswer rr rx bp vw eval w) rounds := by
  apply FrontDigitTrace.couple rr rx (fun x => FrontDigitBoard.witness (rr x) (bp x)) vw
    (realAnswer rr rx bp vw eval) (simAnswer rr rx bp vw eval)
    (fun _ _ htu _ _ hw x => visible rr rx bp vw eval htu hw x) _ rounds B hr ask
  intro t ht w x bit hb
  obtain ⟨p,j,hd,hr',hj,hx,hg⟩ := FrontDigitBoard.diff bit t ht (rr x) (rx x) (bp x)
    (vw x) (row w) (digit w) (fun he => hb (congrArg (eval x) he))
  exact ⟨(p,j),hd,hr',hj,hx,hg⟩

end
end Paper01.FrontBitCell
