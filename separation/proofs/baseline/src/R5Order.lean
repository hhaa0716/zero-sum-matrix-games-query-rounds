import R5PriceSq
import R5LogPrices

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

open Edge2.Coarse.Stair (logN diverges)
variable {j : ℕ} {s₀ c : ℝ}


def inBand (n : ℕ) (s q : ℝ) := 1/s^2 ≤ q ∧ alpha n q ≤ s

def order (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s q B : ℝ) :=
  let r := minimum n D t s (n*q)
  IsLeast {R | admits n D t s R (n*q)} r ∧
  1/24576 ≤ r*s ∧ (r:ℝ)*s ≤ B ∧
  ∃ R, Path n D t s R (n*q) ∧ (R:ℝ)*s ≤ B

theorem order_from [NeZero n] (h : attained n D task s q c)
    (hc : 1≤c) (hp : 0<s) (ha : alpha n q ≤ s) (hu : q ≤ n) (hj : depth n q ≤ j+1) :
    order n D task s q (c*(j+1)) := by
  have k := depth_pos hu
  have e : timeBound n s q = (depth n q:ℝ)/s := by
    unfold timeBound exponentCost
    unfold alpha at ha
    rw [max_eq_left ha,←sq,Real.sqrt_sq hp.le]
  obtain ⟨least,lo,hi,R,path,b⟩ := h
  rw [e] at lo hi b
  have u {r : ℕ} (x : (r:ℝ) ≤ c*((depth n q:ℝ)/s)) : r*s ≤ c*(j+1) := by
    rw [←mul_div_assoc,le_div_iff₀ hp] at x
    exact x.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by linarith))
  rw [div_le_iff₀ hp] at lo
  exact ⟨least,by linarith only [k,lo],u hi,R,path,u b⟩

theorem row_order (spec : productSpec c) (hc : 1≤c) (hC : 4*c≤C)
    (hj : 2≤j) (h : task=.value ∨ j=2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (s : ℝ),
      2*log (log n)/log n ≤ s → s<1/2 →
      inBand n s (lowPrice C j n s) ∧ order n D task s (lowPrice C j n s) (c*(j+1)) := by
  have x : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  unfold productSpec at spec
  filter_upwards [spec,ready_event,iter_runs j,logs_order hj,x.eventually (eventually_ge_atTop C)]
    with n g r it f hCe
  intro _ D s hs hs2
  have N : 1200 ≤ log (n:ℝ) := by linarith [r.1]
  have sp := (base_conditions N hs).1
  let q := lowPrice C j n s
  have cp : 1≤C := by linarith
  have u : 1≤1/s^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have l1 : C*(1/s^2) ≤ q := le_mul_of_one_le_right (by positivity) it.1
  have l2 : 1/s^2 ≤ q := (le_mul_of_one_le_left (by positivity) cp).trans l1
  have l3 : logN j n ≤ q := le_mul_of_one_le_left (by linarith [it.1])
    (one_le_mul_of_one_le_of_one_le cp u)
  have cap : q ≤ (log n)^2 := (mul_le_mul_of_nonneg_left f (by positivity)).trans (low_square r hs hCe)
  obtain ⟨a,b⟩ := price_cap r hs (lt_of_lt_of_le (by positivity) l2) cap
  refine ⟨⟨l2,a⟩,order_from (g D task s q hs hs2 ?_ b) hc sp a (bounded_q sp hs2 b) (it.2 _ l3)⟩
  by_cases e : task=.value
  · subst task
    exact (mul_le_mul_of_nonneg_right (by linarith : c≤C) (by positivity : 0≤1/s^2)).trans l1
  have eq : threshold n task s = RangeProof.F n s/n := by cases task <;> first | contradiction | rfl
  rw [eq]
  have d := h.resolve_left e
  subst j
  change c*(RangeProof.F n s/n) ≤ C*(1/s^2)*log (log n)
  linarith only [mul_le_mul_of_nonneg_left (logsF r hs hs2).2 (by linarith : 0≤c),
    mul_le_mul_of_nonneg_right hC (mul_nonneg (by positivity : 0≤1/s^2)
      (by linarith [r.2.2.1] : 0≤log (log n)))]

#print axioms order_from
#print axioms row_order

end
end RoundBudget

