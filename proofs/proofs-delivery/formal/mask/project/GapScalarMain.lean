import GapScalarSquare
import GapScalarMask
import GapScalarRisk

/-! A single batch estimating even the scalar local saddle gap of a fixed
public candidate has a matching minimax cost in the nonsaturated regime.
The square is binary and its public core rectangle does not vary with the
hidden bits. The only randomization quantified below belongs to the
algorithm. Matrix distributions are internal to the lower-bound proof. -/
namespace Paper01.GapScalarMain
open Finset MeasureTheory Adaptive PathCollision ValueQueryModel Upper.SparseMatching
open GapScalarMoment GapScalarNative GapScalarSquare
open scoped BigOperators Classical
noncomputable section
universe u
variable {N m : ℕ}

def inputBoard (w : GapScalarSquare.Bits N m) : MatrixInput (rowsize N m) :=
  fun i j => table w (i,j)

/-- A finite, explicit lower bound for estimation accuracy ρd/8. The free
candidate and all known pool data are fixed before the single query batch. -/
theorem lower (hN : 65536 ≤ (N:ℝ)) (hm : 0 < m) {d ρ : ℝ}
    (hd : 0 < d) (dt : d ≤ 1/2) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (wide : 8*Real.log (48*(N:ℝ)) ≤ (2*m:ℕ)*d^2)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (Cell (rowsize N m)) ℚ)
    (out : Ω → Transcript (Cell (rowsize N m)) ℚ → ℝ) (q : ℝ)
    (success : ∀ w : GapScalarSquare.Bits N m, Performance μ ask 1 (inputBoard w) q
      {ω | |out ω (observe ask 1 (inputBoard w) ω) - actualGap w ρ| ≤ ρ*d/8}) :
    3*(N:ℝ)*Real.log N/(128*d^2) ≤ q := by
  classical
  have npos : 0 < (N:ℝ) := by linarith
  let _ : NeZero N := ⟨by exact_mod_cast (ne_of_gt npos)⟩
  have logpos : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  let T := Real.log (N:ℝ)/(8*d^2)
  have posT : 0 < T := div_pos logpos (by positivity)
  let scale := 1/((N:ℝ)*T)
  have rate : 0 ≤ scale := (one_div_pos.mpr (mul_pos npos posT)).le
  have bLo := GapScalarRisk.low (show 0<2*m by omega) hd hr wide (fun w => actualGap w ρ)
    (fun z hh => by
      have h := low_bound hm z hr.le hr1 (t:=1/2+d/4) (by linarith) hh
      linarith only [h])
  have bHi := GapScalarRisk.high (show 0<2*m by omega) hd dt hr wide (fun w => actualGap w ρ)
    (fun z i hh => by
      have h := high_bound hm z hr.le hr1 i
      change 1/2+3*d/4 ≤ bitMean z i at hh
      nlinarith only [h,mul_nonneg hr.le (sub_nonneg.mpr hh)])
  have compare (ω : Ω) := by
    let M := GapScalarMask.mask rowAddr (ask ω 0 [])
    let g := fun w : GapScalarSquare.Bits N m =>
      GapScalarNative.flag (ρ*d/2 < out ω (observe ask 1 (inputBoard w) ω))
    have reads z w (eq : ∀ a ∈ M,z a=w a) : g z=g w := by
      unfold g
      rw [GapScalarMask.observation rowAddr inputBoard depends ask ω z w eq]
    have bound := GapScalarTest.contrast hN hd dt M g (fun w => by
      unfold g GapScalarNative.flag; split <;> constructor <;> norm_num) reads
    have cnt : (M.card:ℝ) ≤ (ask ω 0 []).length := by
      exact_mod_cast GapScalarMask.mask_card rowAddr (ask ω 0 [])
    exact le_trans bound (c:= (∑ z, fair z*g z) + scale*((ask ω 0 []).length:ℝ) + 1/16)
      (by change (∑ z, fair z*g z) + scale*(M.card:ℝ) + 1/16 ≤ _
          linarith only [mul_le_mul_of_nonneg_left cnt rate])
  have h := GapScalarNative.native μ ask out inputBoard (fun w => actualGap w ρ)
    fair (GapScalarTest.mixture d) (ρ*d/2) (ρ*d/8) (1/24) (1/24) scale (1/16) q
    fair_nonneg (GapScalarTest.nonneg hd.le dt) fair_sum (GapScalarTest.mass npos d)
    bLo bHi rate success compare
  change (1/3:ℝ) ≤ 1/24+1/24+ (1/((N:ℝ)*T))*q + 1/16 at h
  have h' : (3/16:ℝ) ≤ q/((N:ℝ)*T) := by
    rw [show q/((N:ℝ)*T) = (1/((N:ℝ)*T))*q by ring]; linarith only [h]
  have h'' := (le_div_iff₀ (mul_pos npos posT)).1 h'
  apply le_trans _ h''
  unfold T
  apply le_of_eq
  ring

/-- The same bound with the estimator's absolute scalar error as parameter. -/
theorem accuracy (hN : 65536 ≤ (N:ℝ)) (hm : 0 < m) {e ρ : ℝ}
    (he : 0 < e) (small : e ≤ ρ/16) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (wide : 8*Real.log (48*(N:ℝ)) ≤ (2*m:ℕ)*(8*e/ρ)^2)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (Cell (rowsize N m)) ℚ)
    (out : Ω → Transcript (Cell (rowsize N m)) ℚ → ℝ) (q : ℝ)
    (success : ∀ w : GapScalarSquare.Bits N m, Performance μ ask 1 (inputBoard w) q
      {ω | |out ω (observe ask 1 (inputBoard w) ω) - actualGap w ρ| ≤ e}) :
    3*(N:ℝ)*Real.log N*ρ^2/(8192*e^2) ≤ q := by
  have dt : 8*e/ρ ≤ 1/2 := (div_le_iff₀ hr).2 (by linarith)
  have err : ρ*(8*e/ρ)/8 = e := by field_simp
  have h := lower hN hm (div_pos (by positivity) hr) dt hr hr1 wide μ ask out q
    (by simpa only [err] using success)
  apply le_trans _ h
  apply le_of_eq
  field_simp
  ring

#print axioms lower
#print axioms accuracy
end
end Paper01.GapScalarMain
