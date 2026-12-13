import AdaptiveMoment

namespace Posterior
open Real Finset
noncomputable section

variable {n q : ℕ} {t : Tree n} {θ r : ℝ}

def majorant (W : State n) : ℝ := ∑ j, 4 * (W j)^2

/-- Reinsert a single sign of a row in each selected column. Values c
are signed posteriors from the record without that row's likelihood
factor. The full-path coefficients need not be functions of W alone. -/
theorem removeRow (S : Finset (Fin n)) (c W : State n)
    (link : ∀ j ∈ S, |c j| ≤ 1 ∧
      ∃ b : ℝ, |b| ≤ 1/4 ∧ W j = post |c j| b) :
    ∑ j ∈ S, (c j)^2 ≤ majorant W := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f:=fun j => 4*(W j)^2) (by intros; positivity))
  apply sum_le_sum
  intro j hj
  obtain ⟨hc,b,hb,he⟩ := link j hj
  have hw : Valid |c j| := ⟨abs_nonneg _,hc⟩
  have jmp := (kernel hw hb (by norm_num)).2.2.1
  rw [← he] at jmp
  have hh : |c j| ≤ 2*W j := by linarith [(abs_le.mp jmp).1]
  rw [← sq_abs (c j), show 4*(W j)^2 = (2*W j)^2 by ring]
  exact pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem energy {W : State n} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hw : Good W) :
    majorant W ≤ 32*total θ W + 8*n*θ^2 := by
  have point (j : Fin n) : 4*(W j)^2 ≤ 32*pot θ (W j) + 8*θ^2 := by
    nlinarith [spread hθ hθ1 (hw j), sq_nonneg (W j-2*θ)]
  have bnd := sum_le_sum (s:=univ) (fun j _ => point j)
  rw [sum_add_distrib,← mul_sum _ _ (32:ℝ),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bnd
  unfold majorant total
  exact bnd.trans_eq (by ring)

/-- Endpoint exponential moment at any finite cap, with exactly the constants
in the paper. This includes stopping early and all adaptive sign branches. -/
theorem endpoint (h : Safe r q t) (hr : r ≤ 1/8)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    avg t (fun _ => θ) (fun w => exp (2*r^2*majorant w)) ≤
      exp (2*r^2*(8*n*θ^2) + 1024*r^4*q*θ) := by
  have hW : Good (fun _ : Fin n => θ) := fun _ => ⟨hθ.le,hθ1⟩
  by_cases hr0 : 0 ≤ r
  · have ha : 64*r^2 ≤ 1 := by nlinarith
    have endpt : ∀ w : State n, Good w →
        exp (2*r^2*majorant w) ≤ exp (2*r^2*(8*n*θ^2) + 64*r^2*total θ w) := by
      intro w hw
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (energy hθ hθ1 hw)
        (by positivity : 0 ≤ 2*r^2)).trans_eq (by ring)
    have hi := moment h hW (by linarith) hθ (by positivity) ha endpt
    rw [initial] at hi
    exact hi.trans_eq (by congr 1; ring)
  · cases h with
    | stop =>
      rw [avg,Real.exp_le_exp]
      have he := energy hθ hθ1 hW
      rw [initial] at he
      nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r),
        show 0 ≤ 1024*r^4*(q:ℝ)*θ by positivity]
    | @ask _ _ b _ _ hb => exact (hr0 ((abs_nonneg b).trans hb)).elim

/-- Explicit substitution of the cap and the prior. The small remainder
condition is isolated instead of taking an unproved asymptotic limit. -/
theorem endpointCap {s B : ℝ} (hs : 0 < s) (hB : 0 < B) (hn : 1 ≤ (n:ℝ))
    (h : Safe r q t) (hr : r ≤ 1/8) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (radius : r = 2*B*s) (prior : θ = 100 * log n / (n*s^2))
    (cap : (q:ℝ) ≤ (n:ℝ)/(10^9 * B^4*s^2))
    (small : 2*r^2*(8*n*θ^2) ≤ (99/100)*log n) :
    avg t (fun _ => θ) (fun w => exp (2*r^2*majorant w)) ≤ n := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have rem : 1024*r^4*q*θ ≤ (2048/1250000)*log n := by
    calc
      _ ≤ 1024*r^4*((n:ℝ)/(10^9 * B^4*s^2))*θ := by gcongr
      _ = _ := by rw [radius,prior]; field_simp; ring
  refine (endpoint h hr hθ hθ1).trans ?_
  exact (Real.exp_le_exp.mpr (show 2*r^2*(8*n*θ^2)+1024*r^4*q*θ ≤ log n by
    linarith [Real.log_nonneg hn])).trans_eq (Real.exp_log hn0)

#print axioms removeRow
#print axioms energy
#print axioms endpoint
#print axioms endpointCap
end
end Posterior

