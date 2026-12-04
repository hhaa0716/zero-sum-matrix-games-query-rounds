import PairVisible
import GuardGeometry
import NoisyTerminalCharge
import PairFirst

/-! Bound terminal-column background noise along the actual capped
simulator. An address that is queried repeatedly enters the exceptional
event precisely at its first occurrence. The geometric terminal bound is
integrated over labels for a fixed table; the charge for fresh positive
addresses is integrated over tables for fixed labels. -/
namespace Paper01.PairAdaptive
open Finset Adaptive PairBase NearSimulation
open scoped Classical
noncomputable section
variable {n d r : ℕ} [NeZero n] [NeZero d] {t : ℕ → ℕ}

theorem noise_risk (shape : Geo.Shape n r (t 0) t) (m : ℕ) (ask : Rule (Cell n) ℚ)
    (B : ℕ) :
    ((noiseBad r t m ask B (d:=d)).card : ℝ) ≤
      Fintype.card (PairBase.World n d) * B *
        ((1 / (d : ℝ)) / (GuardReplay.sizes (t 0) t (r-1) : ℝ)) := by
  let T := 2*r+1
  let rule := capped ask B
  let key (j : Fin T) (L : Labels n) := Geo.key (t 0) t j L
  let p := 1 / (GuardReplay.sizes (t 0) t (r-1) : ℝ)
  let termHit (_j : Fin T) (L : Labels n) (q : Cell n) := L.1.2 0 = q.2
  have anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a := by
    simpa only [PairShell.sizes_self] using shape.mono
  have vis (z : Noise n d) (j : Fin T) (u v : Labels n) (he : key j u = key j v) :
      NoiseExposure.fresh rule (reply r t m u) z j =
      NoiseExposure.fresh rule (reply r t m v) z j :=
    fresh_visible anti m ask B z u v j.isLt.le he
  have single (j : Fin T) (L : Labels n) (q : Cell n) :
      ((univ.filter (fun v => key j v = key j L ∧ termHit j v q)).card : ℝ) ≤
        (univ.filter (fun v => key j v = key j L)).card * p := by
    have H := Geo.terminal_early shape j (Nat.le_of_lt_succ j.isLt) L q
    unfold Geo.count Geo.fiber at H
    simpa only [key, termHit, p] using H
  have bound := NoisyTerminalCharge.noisy_terminal (0:Fin d) T B key (reply r t m)
    rule termHit p (by dsimp [p]; positivity) vis (fun j L q => by
      convert! single j L q using 1 <;> congr!)
    (fun L z => capped_budget ask B (sim r t m (L,z)) T)
  apply le_trans _ (bound.trans_eq (by dsimp [p]; ring))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨j,q,hq,hterm,hmark⟩ := (mem_filter.mp hw).2
  obtain ⟨i, hi, fresh⟩ := NoiseExposure.earlier_fresh rule (reply r t m w.1) w.2 hq
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨⟨i,lt_of_le_of_lt hi j.isLt⟩, q, fresh, hmark, hterm.symm⟩

#print axioms noise_risk
end
end Paper01.PairAdaptive
