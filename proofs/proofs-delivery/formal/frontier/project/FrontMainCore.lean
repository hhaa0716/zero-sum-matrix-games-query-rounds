import FrontBudget
import FrontTransfer

/-! Assemble a cofinal family of paired rational square boards into a
lower bound for any private-coin rule on every positive dimension. -/
namespace Paper01.FrontMainCore
open Filter MeasureTheory BinaryReduction.WholeWindow
open Paper01.ValueQueryModel
open scoped Classical
noncomputable section

/-- A dimension, budget envelope, and separability certificate for the
actual rational matrix of each finite world. No algorithm inputs occur
among the coordinates of the board. -/
def Hard (h L m R : ℕ) : Prop :=
  let n := (h*L+1)*m^L
  ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W)
      (A : Bool → W → MatrixInput n),
    (∀ b w, Allowed .rational (A b w)) ∧
    (∀ w, FrontTransfer.val (A false w) + 1/(2*(h:ℝ)*((h:ℝ)*L+1)) ≤
      FrontTransfer.val (A true w)) ∧
    FrontTransfer.Coupled A R (1/((m:ℝ)^L*m))

theorem step (h L : ℕ) (hL : 0<L) (a s : ℝ) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) (t : Task) (usesValue : t=.value ∨ t=.both)
    (R : ℕ) (q : ℕ→ℝ) (hq : FrontBudget.ExponentBudget a q)
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (runs : Family μ .rational t s R q)
    (boards : R ≤ h*L → ∀ m ≥ 2, Hard h L m R) : h*L < R := by
  by_contra! hR
  have low := FrontBudget.eventual_collision (h*L+1) L (by omega) (by omega)
    a ha q hq (1/12) (by norm_num)
  obtain ⟨m,small,hm⟩ := (low.and (eventually_ge_atTop (2:ℕ))).exists
  let n := (h*L+1)*m^L
  have hn : 0<n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨W,fw,nw,A,bounded,sep,coupled⟩ := boards hR m hm
  let := fw
  let := nw
  have separated (w : W) : s < FrontTransfer.val (A true w) - FrontTransfer.val (A false w) := by
    linarith only [hs, sep w]
  apply FrontTransfer.impossible (n:=n) A R s _ bounded separated coupled (μ n) t usesValue
    (q n) _ (runs n hn)
  change (⌈12*q ((h*L+1)*m^L)⌉₊:ℝ) * (1/((m:ℝ)^L*m)) < 1/12
  have order : ((⌈12*q ((h*L+1)*m^L)⌉₊:ℝ)) * (1/((m:ℝ)^L*m)) ≤
      2*(⌈12*q ((h*L+1)*m^L)⌉₊:ℝ)/((m:ℝ)^L*m) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [Nat.cast_nonneg (α:=ℝ) ⌈12*q ((h*L+1)*m^L)⌉₊]
  exact order.trans_lt small

end
end Paper01.FrontMainCore
