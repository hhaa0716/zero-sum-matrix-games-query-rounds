import GapScalarNative
import GapScalarTailLaw
import GapScalarTest

/-! Turning a scalar estimate into a test without assuming anything about
the classifier on matrices outside the two high-probability regimes. -/
namespace Paper01.GapScalarRisk
open Finset GapScalarTest GapScalarMoment GapScalarNative
open scoped Classical
noncomputable section
variable {N m : ℕ}

theorem bad {X : Type*} [Fintype X] (w : X → ℝ) (P E : X → Prop)
    (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    (hm : 23/24 ≤ ∑ z ∈ univ.filter P, w z) (no : ∀ z, P z → ¬ E z) :
    ∑ z, w z*flag (E z) ≤ 1/24 := by
  classical
  have h : ∑ z, w z*flag (E z) + ∑ z ∈ univ.filter P, w z ≤ 1 := by
    rw [sum_filter,← Finset.sum_add_distrib,← hw1]
    apply sum_le_sum
    intro z _
    by_cases p : P z
    · simp [p,flag,no z p]
    · by_cases e : E z <;> simp [p,e,flag,hw]
  linarith

theorem low [NeZero N] {d ρ : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hr : 0 < ρ) (size : 8*Real.log (48*(N:ℝ)) ≤ (m:ℝ)*d^2) (g : Bits N m → ℝ)
    (lower : ∀ z, (∀ i,GapScalarTail.mean z i ≤ 1/2+d/4) → g z ≤ ρ*d/4) :
    ∑ z, fair z * flag (ρ*d/2 < g z+ρ*d/8) ≤ 1/24 := by
  apply bad (X:=Bits N m) fair (fun z => ∀ i, GapScalarTail.mean z i ≤ 1/2+d/4)
    (fun z => ρ*d/2 < g z+ρ*d/8) fair_nonneg fair_sum
  · have mass := GapScalarTail.fair_good (N:=N) (m:=m) hm hd size
    apply mass.trans_eq
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp
  intro z hz
  nlinarith [lower z hz, mul_pos hr hd]

theorem high [NeZero N] {d ρ : ℝ} (hm : 0 < m) (hd : 0 < d) (dt : d ≤ 1/2)
    (hr : 0 < ρ) (size : 8*Real.log (48*(N:ℝ)) ≤ (m:ℝ)*d^2) (g : Bits N m → ℝ)
    (upper : ∀ z i, 1/2+3*d/4 ≤ GapScalarTail.mean z i → 3*(ρ*d)/4 ≤ g z) :
    ∑ z, mixture d z * flag (g z-ρ*d/8 ≤ ρ*d/2) ≤ 1/24 := by
  have npos : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have comp (i : Fin N) : ∑ z : Bits N m, planted (GapScalarScale.row i) d z *
      flag (g z-ρ*d/8 ≤ ρ*d/2) ≤ 1/24 := by
    apply bad _ _ _ (planted_nonneg _ hd.le dt) (planted_sum _ _)
      (GapScalarTail.planted_good i hm hd dt size)
    intro z h
    nlinarith [upper z i h,mul_pos hr hd]
  have ass := sum_le_sum (s:=univ) (fun i _ => comp i)
  rw [← mix_test npos d] at ass
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ass
  apply (mul_le_mul_iff_of_pos_right npos).mp
  linarith

#print axioms low
#print axioms high
end
end Paper01.GapScalarRisk
