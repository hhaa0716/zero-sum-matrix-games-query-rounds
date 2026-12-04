import GapEndPhaseRun
import GapEndPhaseStop

/-! The conditional failure bound for a fresh pool from its actual
branch masses; the test on total row weight is for the analysis only. -/
namespace Paper01.GapEndPhaseRun
open Finset GapEnd GapEndProposal GapEndPhase
noncomputable section
variable {n : ℕ} [NeZero n]

def blocked (A : Board n) (t : ℝ) (anchor : Hist n) (T : ℕ) (F : ℝ) (hp : Hist n) : Bool :=
    decide (T ≤ hp.length+anchor.length ∨ rate A t anchor hp ≤ 1/F)

def bad (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ) (F : ℝ) (hp : Hist n) : ℝ :=
    if blocked A t anchor T F hp || decide (m ≤ hp.length) then 0 else 1

private theorem stall_zero {S I : Type*} [Fintype I] (w : S→I→ℝ) (nx : S→I→S)
    (hit : S→I→Bool) (stop : S→Bool) (m b k : ℕ) (s : S)
    (hx : stop s || decide (m≤k)) : stalled w nx hit stop m b s k = 0 := by
  cases b <;> simp [stalled,hx]

private theorem risk_eq (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    (F : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hA : ∀ i j, 0 ≤ A i j)
    (b : ℕ) (hp : Hist n) :
    phaseMean A t anchor T m (bad A t anchor T m F) b hp =
      stalled (mass A t anchor) advance (fun _ o => o.isSome)
        (blocked A t anchor T F) m b hp hp.length := by
  induction b generalizing hp with
  | zero => rfl
  | succ b ih =>
    by_cases done : m ≤ hp.length ∨ T ≤ hp.length+anchor.length
    · have hx : blocked A t anchor T F hp || decide (m≤hp.length) := by
        rcases done with h|h <;> simp [blocked,h]
      rw [phaseMean, if_pos done, stall_zero _ _ _ _ _ _ _ _ hx]
      simp [bad,hx]
    · obtain ⟨hm,hT⟩ := not_or.mp done
      rw [phaseMean, if_neg done]
      by_cases hd : rate A t anchor hp ≤ 1/F
      · have hx : blocked A t anchor T F hp || decide (m≤hp.length) := by
          simp only [blocked,hd,or_true,decide_true,Bool.true_or]
        rw [stall_zero _ _ _ _ _ _ _ _ hx]
        apply sum_eq_zero
        intro o _
        rw [ih]
        have hnext : rate A t anchor (advance hp o) ≤ 1/F :=
          (div_le_div_of_nonneg_right (ws_advance _ _ _ _ _ ht ht' hA) (ws_pos A t anchor).le).trans hd
        rw [stall_zero _ _ _ _ _ _ _ _
          (by simp only [blocked,hnext,or_true,decide_true,Bool.true_or]),mul_zero]
      · have hx : (blocked A t anchor T F hp || decide (m≤hp.length)) = false := by
          simp only [blocked,hm,hT,hd,or_self,decide_false,Bool.false_or]
        simp only [stalled,hx,Bool.false_eq_true,if_false]
        apply sum_congr rfl
        intro o _
        rw [ih,length_advance]

theorem pStall (A : Board n) (t : ℝ) (anchor : Hist n) (T m b : ℕ)
    (F : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hA : ∀ i j, 0 ≤ A i j)
    (hF : 1 ≤ F) (hlen : 4*F*m ≤ b) :
    phaseMean A t anchor T m (bad A t anchor T m F) b [] ≤ Real.exp (-(m:ℝ)) := by
  rw [risk_eq A t anchor T m F ht ht' hA]
  apply stopped_exhaustion _ _ _ _ _ _ hF (nonneg _ _ ht ht' hA _) (total _ _ _) _ hlen
  intro hp h
  have hr : 1/F < rate A t anchor hp := by
    apply lt_of_not_ge
    intro hle
    simp only [blocked,hle,or_true,decide_true,Bool.true_eq_false] at h
  rw [Fintype.sum_option]
  simpa [accepted_mass] using hr.le

end
end Paper01.GapEndPhaseRun
