import SparseMatching

/-! A finite two-prior test at a fixed scalar threshold in the original
private-tape model. Only individual success events and the bill need to be
measurable. In particular no measurability of the classifier is required. -/
namespace Paper01.GapScalarNative
open MeasureTheory Adaptive PathCollision ValueQueryModel Upper.SparseMatching
open scoped BigOperators Classical
noncomputable section
variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω]

def flag (P : Prop) : ℝ := if P then 1 else 0

private theorem low_point (g z a e : ℝ) :
    flag (|z-g| ≤ e) ≤ 1 - flag (a < z) + flag (a < g+e) := by
  unfold flag
  split_ifs <;> norm_num
  grind [abs_le]

private theorem high_point (g z a e : ℝ) :
    flag (|z-g| ≤ e) ≤ flag (a < z) + flag (g-e ≤ a) := by
  unfold flag
  split_ifs <;> norm_num
  grind [abs_le]

theorem average (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → X → ℝ)
    (g w₀ w₁ : X → ℝ) (paid : Ω → ℝ) (a e b₀ b₁ r c q : ℝ)
    (pos₀ : ∀ x, 0 ≤ w₀ x) (pos₁ : ∀ x, 0 ≤ w₁ x)
    (unit₀ : ∑ x, w₀ x = 1) (unit₁ : ∑ x, w₁ x = 1)
    (bad₀ : ∑ x, w₀ x * flag (a < g x + e) ≤ b₀)
    (bad₁ : ∑ x, w₁ x * flag (g x - e ≤ a) ≤ b₁)
    (rate : 0 ≤ r) (int : Integrable paid μ) (bill : (∫ ω, paid ω ∂μ) ≤ q)
    (meas : ∀ x, MeasurableSet {ω | |z ω x - g x| ≤ e})
    (win : ∀ x, (2/3 : ℝ) ≤ μ.real {ω | |z ω x - g x| ≤ e})
    (contrast : ∀ ω, (∑ x, w₁ x * flag (a < z ω x)) ≤
      (∑ x, w₀ x * flag (a < z ω x)) + r * paid ω + c) :
    (1/3 : ℝ) ≤ b₀+b₁+r*q+c := by
  classical
  let E (x : X) : Set Ω := {ω | |z ω x - g x| ≤ e}
  let h (x : X) : Ω → ℝ := (E x).indicator 1
  have ih (x : X) : Integrable (h x) μ :=
    (integrable_const (1 : ℝ)).indicator (meas x)
  have hflag (x : X) (ω : Ω) : h x ω = flag (|z ω x-g x| ≤ e) := by
    simp only [h,E,Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply,flag]
  have hm (x : X) : (2/3:ℝ) ≤ ∫ ω, h x ω ∂μ := by
    calc
      (2/3:ℝ) ≤ μ.real (E x) := win x
      _ = _ := (integral_indicator_one (μ:=μ) (s:=E x) (meas x)).symm
  let f (ω : Ω) := ∑ x, (w₀ x+w₁ x)*h x ω
  have hi (x : X) : Integrable (fun ω => (w₀ x+w₁ x)*h x ω) μ :=
    (ih x).const_mul _
  have fi : Integrable f μ := integrable_finsetSum _ (fun x _ => hi x)
  have lower : (4/3 : ℝ) ≤ ∫ ω, f ω ∂μ := by
    change (4/3:ℝ) ≤ ∫ ω, ∑ x, (w₀ x+w₁ x)*h x ω ∂μ
    rw [integral_finsetSum _ (fun x _ => hi x)]
    simp only [integral_const_mul]
    calc
      (4/3:ℝ) = (∑ x, (w₀ x+w₁ x))*(2/3) := by
        rw [Finset.sum_add_distrib,unit₀,unit₁]
        norm_num
      _ = _ := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hm x) (add_nonneg (pos₀ x) (pos₁ x))
  have pnt (ω : Ω) : f ω ≤ (1+b₀+b₁+c) + r*paid ω := by
    have low := Finset.sum_le_sum (s:=Finset.univ) (fun (x : X) _ =>
      mul_le_mul_of_nonneg_left (low_point (g x) (z ω x) a e) (pos₀ x))
    have high := Finset.sum_le_sum (s:=Finset.univ) (fun (x : X) _ =>
      mul_le_mul_of_nonneg_left (high_point (g x) (z ω x) a e) (pos₁ x))
    simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      unit₀] at low high
    unfold f
    simp only [hflag,add_mul,Finset.sum_add_distrib]
    linarith [contrast ω]
  have upper := integral_mono fi ((integrable_const (1+b₀+b₁+c)).add (int.const_mul r)) pnt
  change (∫ ω, f ω ∂μ) ≤ ∫ ω, (1+b₀+b₁+c)+r*paid ω ∂μ at upper
  rw [integral_add (integrable_const _) (int.const_mul r),integral_const,probReal_univ,
    one_smul,integral_const_mul] at upper
  linarith [mul_le_mul_of_nonneg_left bill rate]

theorem native {n : ℕ} [Nonempty X] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (board : X → MatrixInput n) (g w₀ w₁ : X → ℝ) (a e b₀ b₁ r c q : ℝ)
    (pos₀ : ∀ x, 0 ≤ w₀ x) (pos₁ : ∀ x, 0 ≤ w₁ x)
    (unit₀ : ∑ x, w₀ x = 1) (unit₁ : ∑ x, w₁ x = 1)
    (bad₀ : ∑ x, w₀ x * flag (a < g x + e) ≤ b₀)
    (bad₁ : ∑ x, w₁ x * flag (g x - e ≤ a) ≤ b₁) (rate : 0 ≤ r)
    (perf : ∀ x, Performance μ ask 1 (board x) q
      {ω | |out ω (observe ask 1 (board x) ω) - g x| ≤ e})
    (contrast : ∀ ω, (∑ x, w₁ x * flag (a < out ω (observe ask 1 (board x) ω))) ≤
      (∑ x, w₀ x * flag (a < out ω (observe ask 1 (board x) ω))) +
        r * ((ask ω 0 []).length : ℝ) + c) :
    (1/3:ℝ) ≤ b₀+b₁+r*q+c := by
  classical
  let x := Classical.choice (inferInstance : Nonempty X)
  have count (ω : Ω) : queryCount (observe ask 1 (board x) ω) = (ask ω 0 []).length := by
    simp [observe,run,queryCount]
  exact average μ (fun ω j => out ω (observe ask 1 (board j) ω)) g w₀ w₁
    (fun ω => ((ask ω 0 []).length:ℝ)) a e b₀ b₁ r c q pos₀ pos₁ unit₀ unit₁
    bad₀ bad₁ rate (by simpa only [count] using (perf x).icost)
    (by simpa only [count] using (perf x).cost) (fun j => (perf j).mwin)
    (fun j => (perf j).win) contrast

#print axioms average
#print axioms native
end
end Paper01.GapScalarNative
