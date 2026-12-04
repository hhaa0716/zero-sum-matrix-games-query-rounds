import FareySeparation
import SingleLog.ZeroBranchPublic

/-! Zero-error exact recovery under the Farey-value promise. The joint
scanner is run once. Its numerical estimate is rounded to a unique public
fraction without any additional query, round, or confidence amplification. -/
namespace Paper01.FareyLasVegas
open Paper01.SingleLog Paper01.FareySeparation Paper01.Adaptive
open Paper01.Upper.IntervalSolver RectangleRun
open scoped Classical
noncomputable section

def K (D : ℕ) : ℕ := D * (D - 1)
def accuracy (D : ℕ) : ℝ := 1/((K D:ℝ)+1)

def roundValue (D : ℕ) (s z : ℝ) : ℝ :=
  if h : ∃ r, BoundedFraction D r ∧ |z-r| ≤ s/2 then h.choose else 0

theorem round_eq {D : ℕ} (hD : 2 ≤ D) {v z : ℝ} (hv : BoundedFraction D v)
    (hz : |z-v| ≤ accuracy D / 2) : roundValue D (accuracy D) z = v := by
  have h : ∃ r, BoundedFraction D r ∧ |z-r| ≤ accuracy D / 2 := ⟨v,hv,hz⟩
  rw [roundValue,dif_pos h]
  have sep : ∀ t, BoundedFraction D t → t ≠ v → 1/((D:ℝ)*(D-1)) ≤ |t-v| := by
    intro t ht ne
    rcases lt_or_gt_of_ne ne with left | right
    · rw [abs_of_neg (sub_neg.mpr left),neg_sub]
      exact separation hD ht hv left
    · rw [abs_of_pos (sub_pos.mpr right)]
      exact separation hD hv ht right
  have hk : (K D:ℝ) = (D:ℝ)*(D-1) := by
    simp only [K,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one]
  have dd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have pos : 0 < (K D:ℝ) := by rw [hk]; exact mul_pos (by linarith) (by linarith)
  have smaller : accuracy D < 1/((D:ℝ)*(D-1)) := by
    rw [←hk]
    exact one_div_lt_one_div_of_lt pos (by linarith)
  by_contra ne
  have lo := sep _ h.choose_spec.1 ne
  have up : |h.choose-v| ≤ accuracy D := by
    have tri := abs_sub_le h.choose z v
    rw [abs_sub_comm h.choose z] at tri
    linarith only [tri,h.choose_spec.2,hz]
  linarith

/-- One finite private-tape law and one rule serve every bounded rational
matrix. Its mean payment is evaluated on that same input's actual history.
The Farey promise restricts the output guarantee only. -/
def ExactAlgorithm (n D R : ℕ) [NeZero n] (budget : ℝ) : Prop :=
  ∃ (Ω : Type) (fin : Fintype Ω) (_inh : Nonempty Ω) (b : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ),
    b ≤ R ∧ ∀ A : Table n, (∀ c, 0≤A c ∧ A c≤1) →
      (∀ w, let tr := run (ask w) (fun _ => A) b
            tr.length = b ∧ queryCount tr ≤ n*n ∧
            (BoundedFraction D (gameValue (ExactBranch.boardPay A)) →
               out w tr = gameValue (ExactBranch.boardPay A))) ∧
      @PrivateTape.uniform Ω fin (fun w => (queryCount (run (ask w) (fun _ => A) b) : ℝ)) ≤ budget

theorem postprocess {n D R : ℕ} [NeZero n] (hD : 2 ≤ D) {budget : ℝ}
    (alg : ZeroBranchPublic.HasJointAlgorithm n (accuracy D) R budget) :
    ExactAlgorithm n D R budget := by
  obtain ⟨Ω,fin,inh,b,ask,out,hb,good⟩ := alg
  refine ⟨Ω,fin,inh,b,ask,(fun w tr => roundValue D (accuracy D) (out w tr).1),hb,?_⟩
  intro A hA
  obtain ⟨path,mean⟩ := good A hA
  refine ⟨?_,mean⟩
  intro w
  obtain ⟨len,cost,cert⟩ := path w
  exact ⟨len,cost,fun hv => round_eq hD hv cert.1⟩

private theorem accuracy_pos (D : ℕ) : 0 < accuracy D := by unfold accuracy; positivity
private theorem accuracy_le_one (D : ℕ) : accuracy D ≤ 1 := by
  unfold accuracy
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (K D)])

/-- Explicit additive batch overhead and a per-input mean bound. -/
theorem window (n D : ℕ) [NeZero n] (hD : 2 ≤ D) :
    ExactAlgorithm n D (2*K D+5) (426240*n*Real.log (2*(n:ℝ))*((K D:ℝ)+1)^4) := by
  have h := postprocess hD (ZeroBranchPublic.window n (accuracy_pos D) (accuracy_le_one D))
  have hc : ⌈1/accuracy D⌉₊ = K D+1 := by
    rw [accuracy,one_div_one_div, ←Nat.cast_add_one]
    exact Nat.ceil_natCast (R:=ℝ) (K D + 1)
  rw [hc] at h
  convert h using 1
  · omega
  · simp [accuracy]

/-- Tuning the positive margin trades a vanishing relative loss in rounds
for quadratic (rather than fourth-power) dependence on K in the fee. -/
theorem margin (n D : ℕ) [NeZero n] (hD : 2 ≤ D) {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1) :
    ExactAlgorithm n D (2*⌈(1+γ)*((K D:ℝ)+1)⌉₊+1)
      (426240*n*Real.log (2*(n:ℝ))*((K D:ℝ)+1)^2/γ^2) := by
  have h := postprocess hD (ZeroBranchPublic.classical_budget n
    (accuracy_pos D) (accuracy_le_one D) hg hg1)
  have hc : (1+γ)/accuracy D = (1+γ)*((K D:ℝ)+1) := by simp [accuracy]
  rw [hc] at h
  convert h using 1
  unfold accuracy
  field_simp

#print axioms round_eq
#print axioms postprocess
#print axioms window
#print axioms margin
end
end Paper01.FareyLasVegas
