import M5TheoremOne
import Q5TableOne
namespace Review.Manuscript
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real Complexity
open scoped Classical
noncomputable section
variable {n : ℕ} {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}
variable {Ω : Type}


def TwoSided (n : ℕ) (D : InputClass) (s c cost : ℝ) :=
  ∀ t, (t = .gap ∨ t = .both) →
    c*cost ≤ Manuscript.Q n D t s ∧ Manuscript.Q n D t s ≤ (4*10^17)*cost

def Row (n : ℕ) [NeZero n] (D : InputClass) (s c cost rounds : ℝ) :=
  TwoSided n D s c cost ∧
  ∃ R : ℕ, Exact n D s R (4*10^17*cost) ∧ (R:ℝ) ≤ (10:ℝ)^10*rounds



theorem positiveBudget [NeZero n] (h : Complexity.Admissible n D t s Q) : 0≤Q := by
  let A : MatrixInput n := fun _ _ => 0
  have ha : Allowed D A := binary_allowed D (fun _ _ => Or.inl rfl)
  obtain ⟨Ω,m,μ,p,a⟩ := h
  let := m
  rcases a with ⟨_,_,_,_,ok⟩|⟨_,_,_,ok⟩
  · exact (integral_nonneg (fun _ => Nat.cast_nonneg _)).trans (ok A ha).2.2.1
  · exact (integral_nonneg (fun _ => Nat.cast_nonneg _)).trans (ok A ha).2.2.1

theorem same [NeZero n] {c price : ℝ} {r : ℕ} (h : Rows.TwoSided n D s c price)
    (cap : Exact n D s r (4*10^17*price)) : TwoSided n D s c price := by
  intro i hi
  have b := cap.forget hi
  have f : terminates n D i s (4*10^17*price) := ofFixed b
  have v : Thin.Q n D i s ≤ Manuscript.Q n D i s := by
    apply le_csInf (show Set.Nonempty {q | terminates n D i s q} from ⟨_,f⟩)
    intro q hq
    exact csInf_le (s:={x | unrestricted n D i s x})
      ⟨0,fun x hx => positiveBudget ((standard n D i s x).2 hx)⟩
      (show unrestricted n D i s q from ⟨inferInstance,toStable hq⟩)
  exact ⟨(h i hi).1.trans v,opt_upper sandwich ⟨0,fun _ => positiveBudget⟩ b⟩

theorem transport [NeZero n] {c price u : ℝ} (h : Rows.Row n D s c price u) :
    Row n D s c price u := by
  obtain ⟨h,r,e,b⟩ := h
  exact ⟨same h e,r,e,b⟩

theorem tableOne :
    (∀ s : ℝ, 0<s → s<1/2 →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      (∀ t, (t = .gap ∨ t = .both) →
        c*(n*log (log n)) ≤ Manuscript.Q n D t s ∧
        Manuscript.Q n D t s ≤ (2*10^17/s^2)*(n*log (log n))) ∧
      ∃ R : ℕ, Exact n D s R ((2*10^17/s^2)*(n*log (log n))) ∧ (R:ℝ) ≤ (10:ℝ)^10/s) ∧
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      Row n D (1/log n) c (n*(log n)^2*log (log n)) (log n)) ∧
    (∀ α : ℝ, 0<α → α<1/2 →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      Row n D ((n:ℝ)^(-α)) c ((n:ℝ)^((1:ℝ)+2*α)*log n)
        ((n:ℝ)^(2*α/3)*log n)) ∧
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      Row n D (√(log n/n)) c ((n:ℝ)^2*log (log n)/log n)
        ((n:ℝ)^((1:ℝ)/3)*(log n)^((2:ℝ)/3))) ∧
    (∀ C : ℝ, 0<C → ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n], ∀ D s, 0<s → s≤C/√(n:ℝ) →
      TwoSided n D s c ((n:ℝ)^2) ∧ Exact n D s 1 ((n:ℝ)^2)) :=
by
  refine ⟨fun _ hs ht => fixed_batches hs ht,?_,?_,?_,?_⟩
  · obtain ⟨c,hc,l⟩ := Rows.logarithmic
    refine ⟨c,hc,?_⟩
    filter_upwards [l] with n j
    intro _ D
    exact transport (j D)
  · intro α ha hb
    obtain ⟨c,hc,l⟩ := Rows.polynomial ha hb
    refine ⟨c,hc,?_⟩
    filter_upwards [l] with n j
    intro _ D
    exact transport (j D)
  · obtain ⟨c,hc,l⟩ := Rows.squareRoot
    refine ⟨c,hc,?_⟩
    filter_upwards [l] with n j
    intro _ D
    exact transport (j D)
  · intro C hc
    obtain ⟨c,hc,l⟩ := Rows.quadratic hc
    refine ⟨c,hc,?_⟩
    filter_upwards [l] with n j
    intro _ D s hs h
    obtain ⟨l,e⟩ := j D s hs h
    exact ⟨same l (e.more (by nlinarith [sq_nonneg (n:ℝ)])),e⟩

#print axioms tableOne
end
end Review.Manuscript

