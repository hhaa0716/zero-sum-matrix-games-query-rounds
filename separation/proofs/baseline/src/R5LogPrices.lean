import R5Product

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

open Edge2.Coarse.Stair (logN diverges)
variable {j : ℕ} {s₀ c : ℝ}


def lowPrice (C : ℝ) (j n : ℕ) (s : ℝ) := C*(1/s^2)*logN j n

theorem logsF (r : ready n)
    (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2) :
    1/s^2 * log (log n) ≤ RangeProof.F n s / n ∧
      RangeProof.F n s / n ≤ 4*(1/s^2)*log (log n) := by
  have N : 1200 ≤ log (n:ℝ) := by linarith [r.1]
  have np : 0<(n:ℝ) := by linarith [r.2.1]
  have xp : 0 < log (n:ℝ) := by linarith
  obtain ⟨sp,h,_⟩ := base_conditions N hs
  have dl := log_in_D N r.2.1 r.2.2.1 hs hs2
  have du : RangeProof.D n s ≤ (log n)^3 := by
    refine le_trans (min_le_right ..) ?_
    rw [div_le_iff₀ (by positivity)]
    have up := pow_le_pow_left₀ zero_le_one h 2
    linarith only [mul_le_mul_of_nonneg_left up xp.le]
  have lu : log (1+RangeProof.D n s) ≤ 4*log (log n) := by
    have e : 1+RangeProof.D n s ≤ (log n)^4 := by
      have a : 1 ≤ (log (n:ℝ))^3 := one_le_pow₀ (by linarith)
      linarith only [du,a,mul_le_mul_of_nonneg_right (by linarith : 2 ≤ log (n:ℝ))
        (by positivity : 0 ≤ (log (n:ℝ))^3)]
    have b := log_le_log (by linarith) e
    rw [log_pow] at b;norm_num at b; exact b
  have ll : log (log n) ≤ log (1+RangeProof.D n s) := log_le_log xp (by linarith)
  rw [show RangeProof.F n s/n = 1/s^2*log (1+RangeProof.D n s) by unfold RangeProof.F; field_simp]
  refine ⟨mul_le_mul_of_nonneg_left ll (by positivity),?_⟩
  linarith only [mul_le_mul_of_nonneg_left lu (by positivity : 0≤1/s^2)]

theorem logs_step (j : ℕ) (x : ℝ) : logN (j+1) x = log (logN j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (log x)

theorem logs_order {k : ℕ} (hj : k≤j) : ∀ᶠ n : ℕ in atTop, logN j n ≤ logN k n := by
  induction j, hj using Nat.le_induction with
  | base => exact Eventually.of_forall fun _ => le_rfl
  | succ j _ ih =>
    filter_upwards [ih,((diverges j).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 0)] with n e p
    rw [logs_step j]
    have h : 0 < logN j n := p
    linarith [log_le_sub_one_of_pos h]

theorem logs_separate (hj : 3≤j) (hc : 0<c) (hC : 1≤C) :
    ∀ᶠ n : ℕ in atTop, C*logN j n < c*log (log n) := by
  have x : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [logs_order hj,x.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp x).eventually (eventually_ge_atTop (300+C/c))] with n e p k
  change logN j n ≤ log (log (log n)) at e
  change 300+C/c ≤ log (log (log n)) at k
  have b : 0<C/c := div_pos (by linarith) hc
  have g := logs_small (by linarith : 300 ≤ log (log (log n))) (by linarith)
  have w := (div_lt_iff₀ hc).mp (by linarith : C/c < log (log (log n)))
  linarith only [mul_le_mul_of_nonneg_left e (by linarith : 0≤C),
    mul_le_mul_of_nonneg_left g hc.le,
    mul_lt_mul_of_pos_right w (by linarith : 0<log (log (log n))),
    mul_nonneg hc.le (sq_nonneg (log (log (log (n:ℝ)))))]

theorem iter_runs (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ logN j n ∧
      (∀ q : ℝ, logN j n ≤ q → depth n q ≤ j+1) := by
  filter_upwards [((diverges j).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1),tendsto_natCast_atTop_atTop.eventually (Review.log_steps j)] with n e p
  refine ⟨e,fun q h => ?_⟩
  have := star_mono h
  unfold depth
  omega

#print axioms logsF
#print axioms logs_separate
#print axioms iter_runs

end
end RoundBudget

