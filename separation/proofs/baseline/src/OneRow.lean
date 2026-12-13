import Records
import Mixture

/-! Section 6. End-to-end one-row estimate for finite records and fixed
other-row parameters. The structural hypothesis is an explicit binary
decision-tree certificate for the input likelihoods at each endpoint.
There are no endpoint expectation or total-variation assumptions. -/
namespace Posterior.Records
open Finset Real Unified
noncomputable section
variable {n : ℕ} {θ r x : ℝ} {R σ : State n}

def replaceRow (R σ : State n) (x : ℝ) := fun j => R j * (1+x*σ j)
def coeff (θ : ℝ) (R σ : State n) := fun j => w θ (R j) * σ j

theorem likelihood (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : ∀ j, 0 ≤ R j) (σ : State n) (x d : ℝ) :
    mass θ d (replaceRow R σ x) =
    mass θ d R * ComplexBound.endpoint univ (coeff θ R σ) x := by
  unfold mass ComplexBound.endpoint
  rw [mul_assoc,← prod_mul_distrib]
  apply congrArg (d * ·)
  apply prod_congr rfl
  intro j _
  rw [replaceRow,splitZ θ _ _ (valid hθ hθ1 (hR j)).1,coeff]
  ring

theorem coeffBound (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : ∀ j, 0 ≤ R j) (hσ : ∀ j, |σ j| ≤ 1) (j : Fin n) :
    |coeff θ R σ j| ≤ w θ (R j) := by
  have hv := (valid hθ hθ1 (hR j)).2
  rw [coeff,abs_mul,abs_of_nonneg hv.1]
  exact mul_le_of_le_one_right hv.1 (hσ j)

def energyRow (θ : ℝ) (R σ : State n) := ∑ j, (coeff θ R σ j)^2

theorem control (hθ : 0 < θ) (hθ1 : θ < 1) (hx : |x| ≤ 1/4)
    (hR : ∀ j, 0 ≤ R j) (hσ : ∀ j, |σ j| ≤ 1) :
    energyRow θ R σ ≤ majorant (law θ (replaceRow R σ x)) := by
  apply le_trans _ (removeRow univ (law θ R) (law θ (replaceRow R σ x)) ?_)
  · apply sum_le_sum
    intro j _
    rw [← sq_abs (coeff θ R σ j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (coeffBound hθ hθ1 hR hσ j) 2
  · intro j _
    obtain ⟨hz,hw⟩ := valid hθ hθ1 (hR j)
    rw [law,abs_of_nonneg hw.1]
    refine ⟨hw.2,x*σ j,?_,splitW θ _ _ hz⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hσ j)).trans hx

variable {τ κ : Type} [DecidableEq τ] {D : τ → ℝ} {Y U : τ → State n}
    {N : ℕ} {T : Finset τ}

theorem integrated (hθ : 0 < θ) (hθ1 : θ < 1) (hr : r ≤ 1/8)
    (hx : |x| ≤ r) (hD : ∀ a ∈ T, 0 ≤ D a) (hY : ∀ a ∈ T, ∀ j, 0 ≤ Y a j)
    (hU : ∀ a ∈ T, ∀ j, |U a j| ≤ 1)
    (run : ∃ t, Run D (fun a => replaceRow (Y a) (U a) x) r N 1 (fun _ => 1) T t) :
    (∑ a ∈ T, mass θ (D a) (Y a) * ComplexBound.endpoint univ (coeff θ (Y a) (U a)) x *
      exp (2*r^2*energyRow θ (Y a) (U a))) ≤
      exp (2*r^2*(8*n*θ^2) + 1024*r^4*N*θ) := by
  obtain ⟨t,ht⟩ := run
  have e := Posterior.endpoint ht.safe hr hθ hθ1.le
  rw [← start ht hθ hθ1 (by linarith) (fun w => exp (2*r^2*majorant w))] at e
  apply le_trans _ e
  apply sum_le_sum
  intro a ha
  rw [← likelihood hθ hθ1 (hY a ha)]
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (control hθ hθ1 (by linarith : |x| ≤ 1/4)
      (hY a ha) (hU a ha)) (by positivity)
  · apply mul_nonneg (hD a ha)
    apply prod_nonneg
    intro j _
    have e' : |x*U a j| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hU a ha j)).trans hx
    exact (valid hθ hθ1 (mul_nonneg (hY a ha j) (show 0 ≤ 1+x*U a j by
      linarith [(abs_le.mp e').1]))).1.le

/-- At a complete record, Y contains all non-target marked factors and U
the target signs, zero at unread columns. The displayed probabilities
are computed by mixing the fresh signs over the column marks. -/
theorem oneRow (X : Finset κ) (b p q : κ → ℝ) (L : ℕ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hr : 0 < r) (hr' : r ≤ 1/8)
    (hb : ∀ x ∈ X, |b x| ≤ r/2)
    (hp : ∀ x ∈ X, 0 ≤ p x) (hq : ∀ x ∈ X, 0 ≤ q x)
    (mp : ∑ x ∈ X, p x = 1) (mq : ∑ x ∈ X, q x = 1)
    (mom : ∀ k ≤ L, ∑ x ∈ X, p x * (b x)^k = ∑ x ∈ X, q x * (b x)^k)
    (hD : ∀ a ∈ T, 0 ≤ D a) (hY : ∀ a ∈ T, ∀ j, 0 ≤ Y a j)
    (hU : ∀ a ∈ T, ∀ j, |U a j| ≤ 1)
    (run : ∀ x : ℝ, |x| = r →
      ∃ t, Run D (fun a => replaceRow (Y a) (U a) x) r N 1 (fun _ => 1) T t)
    (scale : exp (2*r^2*(8*n*θ^2) + 1024*r^4*N*θ) ≤ n) :
    (∑ a ∈ T, |(∑ i ∈ X, p i * mass θ (D a) (replaceRow (Y a) (U a) (b i))) -
                ∑ i ∈ X, q i * mass θ (D a) (replaceRow (Y a) (U a) (b i))|) ≤
      4*n*(1/2:ℝ)^L := by
  have endpt (x : ℝ) (hx : |x| = r) :=
    (integrated hθ hθ1 hr' hx.le hD hY hU (run x hx)).trans scale
  have aux := Mixture.row_l1 X b p q L T (fun _ => univ)
    (fun a => coeff θ (Y a) (U a)) (fun a => mass θ (D a) (Y a))
    (fun a => energyRow θ (Y a) (U a)) hr (by linarith) hb hp hq mp mq mom
    (fun a ha => mul_nonneg (hD a ha) (prod_nonneg fun j _ => (valid hθ hθ1 (hY a ha j)).1.le))
    (fun a ha j _ => (coeffBound hθ hθ1 (hY a ha) (hU a ha) j).trans
      (valid hθ hθ1 (hY a ha j)).2.2) (fun _ _ => le_rfl)
    (endpt r (abs_of_pos hr)) (endpt (-r) (by rw [abs_neg,abs_of_pos hr]))
  apply le_trans _ aux
  apply le_of_eq
  apply sum_congr rfl
  intro a ha
  simp only [likelihood hθ hθ1 (hY a ha)]

#print axioms likelihood
#print axioms integrated
#print axioms oneRow
end
end Posterior.Records

