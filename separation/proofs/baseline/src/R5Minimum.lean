import R5Lower
import T4Upper
import RoundTheorems

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Filter

/-- Private probability spaces, successful events and expected distinct cost.
The universe choice places no restriction on (countable or uncountable) laws. -/
def admits (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s : ℝ) (R : ℕ) (Q : ℝ) :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ FirstReadAlgorithm (n:=n) μ D t s R Q

def minimum (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s Q : ℝ) :=
  Unified.opt (fun R => admits n D t s R Q)

def upperSpec (s C : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (q : ℝ), C ≤ q → q ≤ n →
      ∃ R, Bandit.Limited n D .value s R (n*q) ∧ (R:ℝ) ≤ C*(depth n q:ℝ)

def exactSpec (s C : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (Q : ℝ), C*n ≤ Q → Q ≤ (n:ℝ)^2 →
     let r := minimum n D .value s Q
     IsLeast {R | admits n D .value s R Q} r ∧
     (depth n (Q/n):ℝ)/22 ≤ r ∧ (r:ℝ) ≤ C*(depth n (Q/n):ℝ) ∧
     ∃ R, Bandit.Limited n D .value s R Q ∧ (R:ℝ) ≤ C*(depth n (Q/n):ℝ)

theorem combine13 (hs : 0<s) (hs1 : s<1) (upper : ∃ u : ℝ, 1 ≤ u ∧ upperSpec s u) :
    ∃ C : ℝ, 1≤C ∧ exactSpec s C := by
  obtain ⟨u,hu,up⟩ := upper
  obtain ⟨l,hl,lo⟩ := theorem13_lower.{0} hs hs1
  let C := max u l
  refine ⟨C,hu.trans (le_max_left ..),?_⟩
  unfold exactSpec
  filter_upwards [up,lo] with n above below
  intro inst D Q hQ hQ'
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc : C ≤ Q/n := (le_div_iff₀ hn).mpr hQ
  have hq : Q/n ≤ n := (div_le_iff₀ hn).mpr (by rwa [←sq])
  have cost : n*(Q/n) = Q := mul_div_cancel₀ _ hn.ne'
  obtain ⟨B,run,hB⟩ := above D (Q/n) ((le_max_left ..).trans hc) hq
  rw [cost] at run
  have hi := hB.trans (mul_le_mul_of_nonneg_right (le_max_left u l) (Nat.cast_nonneg _))
  have ok : admits n D .value s B Q := run.model
  obtain ⟨least,leB⟩ := Unified.attain (M:=fun R => admits n D .value s R Q) ok
  refine ⟨least,?_,(Nat.cast_le.mpr leB).trans hi,B,run,hi⟩
  let r := minimum n D .value s Q
  have opt : admits n D .value s r Q := least.1
  obtain ⟨Ω,m,μ,prob,alg⟩ := opt
  let := m
  let := prob
  have hr := below D (Q/n) ((le_max_right ..).trans hc) hq μ r
  rw [cost] at hr
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<22)).mpr
  rw [mul_comm]
  exact_mod_cast hr alg

#print axioms combine13
end
end RoundBudget

