import FullAdaptiveUnion
import NoiseExposure

/-! Joint hidden-label / noisy-query collisions. The geometric estimate
conditions on a fixed noise grid, while the expected number of freshly
marked cells conditions on a fixed label world. Both integrations are over
finite spaces, so no independence of an adaptively chosen address is assumed. -/
namespace Paper01.NoisyTerminalCharge
open Finset Adaptive NoiseExposure
open scoped Classical
noncomputable section

theorem noisy_terminal {W K C A : Type*} [Fintype W] [Fintype C] [DecidableEq C]
    {d : ℕ} (a0 : Fin d) (T B : ℕ) (key : Fin T → W → K)
    (reply : W → ℕ → C → Fin d → A) (ask : Rule C A)
    (hit : Fin T → W → C → Prop) (p : ℝ) (hp : 0 ≤ p)
    (visible : ∀ (z : C → Fin d) (j : Fin T) (u v : W), key j u = key j v →
      fresh ask (reply u) z j = fresh ask (reply v) z j)
    (cell : ∀ (j : Fin T) (u : W) (q : C),
      ((univ.filter (fun v => key j v = key j u ∧ hit j v q)).card : ℝ) ≤
        (univ.filter (fun v => key j v = key j u)).card*p)
    (budget : ∀ w (z : C → Fin d),
      queryCount (run ask (fun j q => reply w j q (z q)) T) ≤ B) :
    ((univ.filter (fun wz : W × (C → Fin d) => ∃ j : Fin T,
      ∃ q ∈ fresh ask (reply wz.1) wz.2 j, wz.2 q = a0 ∧ hit j wz.1 q)).card : ℝ) ≤
      Fintype.card (W × (C → Fin d)) * ((B:ℝ)/d * p) := by
  classical
  let marked (z : C → Fin d) (j : Fin T) (w : W) :=
    (fresh ask (reply w) z j).filter (fun q => z q = a0)
  have markVisible (z : C → Fin d) (j : Fin T) (u v : W) (h : key j u = key j v) :
      marked z j u = marked z j v := by simp only [marked, visible z j u v h]
  have cost (w : W) : (∑ z, ∑ j, ((marked z j w).card:ℝ)) ≤
      Fintype.card (C → Fin d) * ((B:ℝ)/d) := by
    have h : (d:ℝ) * (∑ z, ∑ j, ((marked z j w).card:ℝ)) ≤
        (Fintype.card (C → Fin d):ℝ)*B := by
      exact_mod_cast sum_fresh_marked_le ask (reply w) T B a0 (budget w)
    rw [← mul_div_assoc]
    have hd : (0:ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt a0.isLt
    exact (le_div_iff₀ hd).mpr (by linarith)
  have bound := FullAdaptiveUnion.product_charge key marked hit p ((B:ℝ)/d)
    hp markVisible (fun _ t w q _ => cell t w q) cost
  apply le_trans ?_ bound
  apply Nat.cast_le.mpr
  apply card_le_card
  intro wz hw
  obtain ⟨j,q,hq,mark,other⟩ := (mem_filter.mp hw).2
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨j,q,mem_filter.mpr ⟨hq,mark⟩,other⟩

#print axioms noisy_terminal
end
end Paper01.NoisyTerminalCharge
