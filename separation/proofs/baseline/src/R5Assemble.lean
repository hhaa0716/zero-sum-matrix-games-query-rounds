import R5Outer

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

/-- The only special estimator needed by the assembly, on the exact linear
multiplier scale. -/
def Estimation (C : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (s q : ℝ),
    2*log (log n)/log n ≤ s → s<1/2 → C*(1/s^2) ≤ q → q ≤ n →
    ∃ R, Bandit.Limited n D .value s R (n*q) ∧ (R:ℝ) ≤ C*(depth n q:ℝ)/s

def productSpec (C : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (t : Task) (s q : ℝ),
    2*log (log n)/log n ≤ s → s<1/2 → C*threshold n t s ≤ q → q ≤ (n:ℝ)*s^2/1000 →
    attained n D t s q C

theorem combineC (estimate : ∃ c : ℝ, 1 ≤ c ∧ Estimation c) :
    ∃ C : ℝ, 1 ≤ C ∧ productSpec C := by
  obtain ⟨c,hc,rates⟩ := estimate
  let C := max ((10:ℝ)^17) (8*c)
  have big : 10^17 ≤ C := le_max_left ..
  have v : 8*c ≤ C := le_max_right ..
  have hC : 1 ≤ C := by linarith
  refine ⟨C,hC,?_⟩
  unfold productSpec
  unfold Estimation at rates
  filter_upwards [ready_event,rates] with n r val
  intro _ D t s q hs hs2 hq hq1
  have hn : 1200 ≤ log (n:ℝ) := by linarith [r.1]
  have sp := (base_conditions hn hs).1
  have qq := bounded_q sp hs2 hq1
  have hl := generous hn r.2.1 r.2.2.1 hs hs2 hC hq
  have hp : 1 ≤ threshold n t s := (threshold_bound (task:=t) hn r.2.1 r.2.2.1 hs hs2 le_rfl).1
  by_cases budget : 64*s ≤ alpha n q ∨ (10:ℝ)^17*(RangeProof.F n s/n) ≤ q
  · exact (exterior D t r hs hs2 hl hq1 budget).mono big
  push Not at budget
  have below : (10:ℝ)^17*threshold n t s ≤ q :=
    (mul_le_mul_of_nonneg_right big (by linarith : 0≤threshold n t s)).trans hq
  have eq : t=.value := by
    cases t with
    | value => rfl
    | gap => exact (budget.2.not_ge below).elim
    | both => exact (budget.2.not_ge below).elim
  subst t
  have good : c*(1/s^2) ≤ q :=
    (mul_le_mul_of_nonneg_right (by linarith : c ≤ C) (by positivity : 0≤1/s^2)).trans hq
  obtain ⟨R,path,e⟩ := val D s q hs hs2 good qq
  exact certify hn r.2.1 r.2.2.1 hs hs2 hl hq1
    ⟨R,finite_path path,(moderate_scale sp qq budget.1.le (by linarith : 0<c) e).trans
      (mul_le_mul_of_nonneg_right v (time_nn n s q))⟩

#print axioms combineC

end
end RoundBudget

