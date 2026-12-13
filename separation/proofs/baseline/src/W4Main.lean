import W4Select
import W4Extract
import S4End
import W4Unified
import Z3Main

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

open BinaryReduction.WholeWindow Complexity Filter

theorem blocks (U : BlockParam P) : Block P U.B := by
  apply from_frames U
  intro J t k I fI ne a x h r hk ht v hs w hw
  exact make_frames U h r hk ht v hs w hw

theorem machine (U : BlockParam P) (_hs : 0<s) (D : InputClass) :
    Exact n D s (3*⌈(M:ℝ)/U.B⌉₊) (4*charge P) :=
  (blocks P U).solve U.bp D

theorem full_upper :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s<1 →
      ∃ R : ℕ, Exact n D s R ((10:ℝ)^17 * RangeProof.F n s) ∧ (R:ℝ) ≤ (10:ℝ)^10/s :=
  batched_pathwise machine

theorem full_range {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) → ∀ s, 0<s → s≤s0 →
      (c*RangeProof.F n s ≤ optimum P n D t s ∧
       optimum P n D t s ≤ (10:ℝ)^17 * RangeProof.F n s) ∧
      ∃ R : ℕ, Exact n D s R ((10:ℝ)^17 * RangeProof.F n s) ∧ (R:ℝ) ≤ (10:ℝ)^10/s :=
  batched machine h0 h1

/-- Paper normalization. The outer dimension factor is separate. -/
def paperF (n : ℕ) (s : ℝ) := (1/s^2) * log (1+min (n*s^2) (log n/s^2))

theorem notation_eq (n : ℕ) (s : ℝ) : RangeProof.F n s = n * paperF n s := by
  change n/s^2 * log (1+min (n*s^2) (log n/s^2)) = _
  unfold paperF
  ring

theorem strategies {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s≤s0 →
      (∀ t, (t = .gap ∨ t = .both) →
        c*(n*paperF n s) ≤ optimum unrestricted n D t s ∧
        optimum unrestricted n D t s ≤ (10:ℝ)^17*(n*paperF n s)) ∧
      ∃ R : ℕ, Exact n D s R ((10:ℝ)^17*(n*paperF n s)) ∧ (R:ℝ) ≤ (10:ℝ)^10/s := by
  obtain ⟨c,hc,y⟩ := full_range h0 h1
  refine ⟨c,hc,?_⟩
  filter_upwards [y] with m a
  intro z D s hs h
  rw [←notation_eq]
  exact ⟨fun t ht => (a unrestricted standard D t ht s hs h).1,
    (a unrestricted standard D .both (Or.inr rfl) s hs h).2⟩

theorem fixed_batches {s : ℝ} (hs : 0<s) (hs' : s<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      (∀ t, (t = .gap ∨ t = .both) →
        c*(n*log (log n)) ≤ optimum unrestricted n D t s ∧
        optimum unrestricted n D t s ≤ (2*10^17/s^2)*(n*log (log n))) ∧
      ∃ R : ℕ, Exact n D s R ((2*10^17/s^2)*(n*log (log n))) ∧ (R:ℝ) ≤ (10:ℝ)^10/s := by
  obtain ⟨c,hc,y⟩ := full_range hs hs'
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [y,logs.eventually (eventually_ge_atTop (4/s^2))] with m a lg
  intro z D
  obtain ⟨l,u⟩ := fixed_compare hs (by linarith) (Nat.cast_pos.mpr (NeZero.pos m)) lg
  have bound : (10:ℝ)^17 * RangeProof.F m s ≤ (2*10^17/s^2)*(m*log (log m)) :=
    (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 10^17)).trans_eq (by ring)
  obtain ⟨_,r,alg,cap⟩ := a unrestricted standard D .both (Or.inr rfl) s hs le_rfl
  refine ⟨fun t ht => ?_,r,alg.more bound,cap⟩
  have e := (a unrestricted standard D t ht s hs le_rfl).1
  exact ⟨(mul_le_mul_of_nonneg_left l hc.le).trans e.1,e.2.trans bound⟩

#print axioms blocks
#print axioms machine
#print axioms full_upper
#print axioms full_range
#print axioms strategies
#print axioms fixed_batches
end
end Thin

