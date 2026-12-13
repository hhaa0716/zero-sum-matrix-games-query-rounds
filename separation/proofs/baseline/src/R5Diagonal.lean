import R5Constant
import R5Exclusion

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

open Edge2.Coarse.Stair (logN diverges)
variable {j : ℕ} {s₀ c : ℝ}


def constantLower (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s q ε : ℝ) :=
  2-ε ≤ minimum n D t s (n*q) * s

/-- Separation at optimal order of rounds. The value budget has j
iterated logs, the strategy and joint budgets have two. The low price
cannot support a strategy even with unrestricted stopping. -/
theorem diagonal_low (h0 : 0<s₀) (h1 : s₀<1/2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ j : ℕ, 3 ≤ j → ∀ V C : ℝ, 4*A ≤ V → 4*A ≤ C →
    ∀ ε : ℝ, 0<ε → ∃ η : ℝ, 0<η ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (s : ℝ),
      2*log (log n)/log n ≤ s → s ≤ s₀ →
      let v := lowPrice V j n s
      let w := C*(1/s^2)*log (log n)
      order n D .value s v (A*(j+1)) ∧
      order n D .gap s w (A*(2+1)) ∧
      order n D .both s w (A*(2+1)) ∧
      ¬Complexity.Admissible n D .gap s (n*v) ∧
      ¬Complexity.Admissible n D .both s (n*v) ∧
      (s ≤ η → constantLower n D .value s v ε ∧
       constantLower n D .gap s w ε ∧ constantLower n D .both s w ε) := by
  obtain ⟨A,hA,spec⟩ := theoremC
  refine ⟨A,hA,?_⟩
  intro j hj V C hv hc ε ep
  obtain ⟨η,hη,lb⟩ := near_lower ep
  have a := row_order (task:=.value) (j:=j) spec hA hv (by omega) (Or.inl rfl)
  have b := row_order (task:=.gap) (j:=2) spec hA hc le_rfl (Or.inr rfl)
  have c := row_order (task:=.both) (j:=2) spec hA hc le_rfl (Or.inr rfl)
  have d := no_strategies hj h0 h1 (by linarith : 1 ≤ V)
  refine ⟨η,hη,?_⟩
  filter_upwards [a,b,c,d,ready_event] with n a' b' c' d' r
  intro nz D s hs hs2
  have u := hs2.trans_lt h1
  obtain ⟨iv,ov⟩ := a' D s hs u
  obtain ⟨ig,og⟩ := b' D s hs u
  obtain ⟨ij,oj⟩ := c' D s hs u
  obtain ⟨ng,nj⟩ := d' D s hs hs2
  have np : 1 < (n:ℝ) := by linarith [r.2.1]
  have sp := (base_conditions (by linarith [r.1] : 1200 ≤ log (n:ℝ)) hs).1
  refine ⟨ov,?_,?_,ng,nj,?_⟩
  · simpa [lowPrice,logN] using og
  · simpa [lowPrice,logN] using oj
  intro small
  exact ⟨lb n D .value s _ np sp small iv _ ov.1.1,
    lb n D .gap s _ np sp small ig _ og.1.1,lb n D .both s _ np sp small ij _ oj.1.1⟩

#print axioms diagonal_low
#print axioms diagonal_high
#print axioms sharp_lower
#print axioms theoremC

end
end RoundBudget

