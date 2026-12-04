import FrontPointwiseCore
import FrontPadSize
import FrontPadNative
import FrontWitness
import FrontSearchWitness

/-! A pointwise work lower bound on every sufficiently large square,
under one common threshold and constant for the three output tasks. -/
namespace Paper01.FrontPointwise
open MeasureTheory BinaryReduction.WholeWindow
universe u

/-- The constants may depend on the two block parameters and precision.
They precede the dimension, batch cap, task, and private probability law. -/
theorem every_dimension (h L : ℕ) (hh : 0<h) (hL : 0<L) (s : ℝ)
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R ≤ h*L →
      ∀ (t : Task) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ℝ), HasAlgorithm (n:=n) μ .rational t s R q →
        c*(n:ℝ)^(1+1/(L:ℝ)) ≤ q := by
  obtain ⟨M, block⟩ := FrontPointwiseCore.threshold.{u} h L hh hL s hs
  obtain ⟨C,hC,bracket⟩ := FrontPadSize.bracket (h*L+1) L (by omega) hL
  obtain ⟨N, enough⟩ := bracket (max 2 M)
  refine ⟨1/(288*C),by positivity,N,?_⟩
  intro n hn _ R hR t Ω _ μ _ q alg
  obtain ⟨m,hm,hm0,fit,size⟩ := enough n hn
  have hm2 : 2≤m := (le_max_left ..).trans hm
  let dim := (h*L+1)*m^L
  let : NeZero dim := ⟨(Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hm0)).ne'⟩
  have small := FrontPadNative.restrict (n:=dim) fit alg
  have hard : FrontMainCore.Hard h L m R := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    exact FrontWitness.hard h l m R hh hm2 hR
  have search : FrontSearchCore.Hard h L m R s hm0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    exact FrontSearchWitness.hard h l m R hh hm2 hR s (by simpa using hs)
  have cost := block m ((le_max_right ..).trans hm) hm2 R t q μ hard search small
  calc
    _ ≤ (1/(288*C))*(C*((m:ℝ)^L*m)) := mul_le_mul_of_nonneg_left size (by positivity)
    _ = (m:ℝ)^L*m/288 := by field_simp
    _ ≤ q := cost

#print axioms every_dimension
end Paper01.FrontPointwise
