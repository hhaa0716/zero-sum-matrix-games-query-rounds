import FrontFeasible
import FrontPadNative
import FrontPadSize

/-! Dimension lifting and exponent substitution for a binary layered family.
The game reduction is supplied independently, through its finite-dimensional
budget bound. No regularity of the family of rules in n is used. -/
namespace Paper01.FrontBitRateCore
open Filter MeasureTheory BinaryReduction.WholeWindow
universe u
noncomputable section

def Feasible (t : Task) (a s : ℝ) (R : ℕ) : Prop :=
  ∃ (Ω : ℕ → Type u) (spaces : ∀ n, MeasurableSpace (Ω n)),
    letI := spaces
    ∃ (μ : (n : ℕ) → Measure (Ω n)), (∀ n, IsProbabilityMeasure (μ n)) ∧
      ∃ q : ℕ → ℝ, FrontBudget.ExponentBudget a q ∧ Family μ .binary t s R q

theorem restrict {t : Task} {a s : ℝ} {R : ℕ} (run : FrontRates.Feasible.{u} t a s R) :
    Feasible.{u} t a s R := by
  obtain ⟨Ω,spaces,μ,hp,q,budget,family⟩ := run
  let := spaces
  exact ⟨Ω,spaces,μ,hp,q,budget,restrict_binary family⟩

def FiniteBlock (h L : ℕ) (s κ : ℝ) : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∀ (_hm : 2≤m) (R : ℕ) (_hr : R≤h*L) (t : Task) (q : ℝ)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    let n := ((h*L+1)*m^L)*(2*h)
    ∀ [NeZero n], HasAlgorithm (n:=n) μ .binary t s R q → (m:ℝ)^L*m/κ ≤ q

theorem every_dimension_of_block {h L : ℕ} (hh : 0<h) (hL : 0<L) {s κ : ℝ} (hp : 0<κ)
    (hard : FiniteBlock.{u} h L s κ) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R ≤ h*L →
      ∀ (t : Task) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ℝ), HasAlgorithm (n:=n) μ .binary t s R q →
        c*(n:ℝ)^(1+1/(L:ℝ)) ≤ q := by
  obtain ⟨M,block⟩ := hard
  let D := (h*L+1)*(2*h)
  have hD : 0<D := by dsimp [D]; positivity
  obtain ⟨C,hC,bracket⟩ := FrontPadSize.bracket D L hD hL
  obtain ⟨N,enough⟩ := bracket (max 2 M)
  refine ⟨1/(κ*C),by positivity,N,?_⟩
  intro n hn _ R hr t Ω _ μ _ q alg
  obtain ⟨m,hm,hm0,fit,size⟩ := enough n hn
  let b := ((h*L+1)*m^L)*(2*h)
  have dim : D*m^L=b := by dsimp [D,b]; ac_rfl
  have hpos : 0<b := by dsimp [b]; positivity
  let : NeZero b := ⟨hpos.ne'⟩
  have within : b≤n := dim ▸ fit
  have small := FrontPadNative.restrict (n:=b) within alg
  have cost := block m ((le_max_right ..).trans hm) ((le_max_left ..).trans hm) R hr t q μ small
  calc
    _ ≤ (1/(κ*C))*(C*((m:ℝ)^L*m)) := mul_le_mul_of_nonneg_left size (by positivity)
    _ = (m:ℝ)^L*m/κ := by field_simp
    _ ≤ q := cost

theorem step_of_block {h L : ℕ} (hh : 0<h) (hL : 0<L) {a s κ : ℝ} (hp : 0<κ)
    (hard : FiniteBlock.{u} h L s κ) (ha : a<1/(L:ℝ)) {t : Task} {R : ℕ}
    (run : Feasible.{u} t a s R) : h*L<R := by
  by_contra! hr
  obtain ⟨M,block⟩ := hard
  obtain ⟨Ω,spaces,μ,hprob,q,budget,family⟩ := run
  let := spaces
  let := hprob
  let D := (h*L+1)*(2*h)
  have hD : 0<D := by dsimp [D]; positivity
  have low := FrontBudget.eventual_cost D L hD hL a ha q budget (12/κ) (by positivity)
  obtain ⟨m,near,hm⟩ := (low.and (eventually_ge_atTop (max M 2))).exists
  have hm2 := (le_max_right ..).trans hm
  have hm0 : 0<m := by omega
  let b := ((h*L+1)*m^L)*(2*h)
  have dim : D*m^L=b := by dsimp [D,b]; ac_rfl
  have hb : 0<b := by dsimp [b]; positivity
  let : NeZero b := ⟨hb.ne'⟩
  have cost := block m ((le_max_left ..).trans hm) hm2 R hr t (q b) (μ b) (family b hb)
  rw [dim] at near
  have hz : 0<(m:ℝ)^L*m := by positivity
  have hcost := (div_le_iff₀ hp).mp cost
  have upper : (12*q b+1)*2 < (12/κ)*((m:ℝ)^L*m) := by
    apply (div_lt_iff₀ hz).mp
    simpa only [mul_div_assoc] using near
  have hi := (lt_div_iff₀ hp).mp
    (show (12*q b+1)*2 < 12*((m:ℝ)^L*m)/κ by simpa only [div_mul_eq_mul_div] using upper)
  have qp : 0 ≤ q b := (div_nonneg hz.le hp.le).trans cost
  nlinarith only [hi,hcost,hp,mul_nonneg qp hp.le]

end
end Paper01.FrontBitRateCore

