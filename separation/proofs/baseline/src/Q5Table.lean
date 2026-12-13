import W4Paper
import B6End
import Q5Size

namespace Review
open Real Filter Thin Complexity BinaryReduction.WholeWindow
noncomputable section
namespace Rows
variable {n : ℕ} {s α : ℝ}

def TwoSided (n : ℕ) (D : InputClass) (s c cost : ℝ) :=
  ∀ t, (t = .gap ∨ t = .both) →
    c*cost ≤ Thin.Q n D t s ∧ Thin.Q n D t s ≤ (4*10^17)*cost

def Row (n : ℕ) [NeZero n] (D : InputClass) (s c cost rounds : ℝ) :=
  TwoSided n D s c cost ∧
  ∃ R : ℕ, Exact n D s R (4*10^17*cost) ∧ (R:ℝ) ≤ (10:ℝ)^10*rounds

def Valid (n : ℕ) [NeZero n] (D : InputClass) (s c : ℝ) :=
   (∀ t, (t = .gap ∨ t = .both) →
     c*(n*paperF n s) ≤ Thin.Q n D t s ∧ Thin.Q n D t s ≤ (10:ℝ)^17*(n*paperF n s)) ∧
   ∃ R : ℕ, Exact n D s R ((10:ℝ)^17*(n*paperF n s)) ∧ (R:ℝ) ≤ (10:ℝ)^10/s

theorem regime : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∀ D s, 0<s → s ≤ 1/4 → Valid n D s c :=
  (theoremOne (s0:=1/4) (α:=1/4) (by norm_num) (by norm_num) (by norm_num)).1

theorem largeLog : ∀ᶠ n : ℕ in atTop, 16 ≤ log n :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop _)

theorem negPower (ha : 0<α) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-α) ≤ 1/4 := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(-α)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  exact h.eventually (ge_mem_nhds (by norm_num))

variable [NeZero n] {D : InputClass} {c b y g : ℝ}

theorem compare (hc : 0<c) (v : Valid n D s c) (lo : b*y ≤ RangeProof.F n s)
    (hi : RangeProof.F n s ≤ 4*y) : TwoSided n D s (c*b) y := by
  rw [notation_eq] at lo hi
  intro t ht
  obtain ⟨l,u⟩ := v.1 t ht
  rw [mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left lo hc.le).trans l,
    u.trans ((mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 10^17)).trans_eq
      (by ring))⟩

theorem faster (hs : 0<s) (_hl : 0 ≤ log n) (hc : 0<c) (v : Valid n D s c)
    (lo : b*y ≤ RangeProof.F n s) (hi : n*Dcost n s ≤ 4*y)
    (g0 : s^(-(2:ℝ)/3)*log n = g)
    (alg : ∃ R : ℕ, Exact n D s R (40000000000000*n*Dcost n s) ∧
       (R:ℝ) ≤ 25600000*s^(-(2:ℝ)/3)*log n ∧ (R:ℝ) ≤ 25600000/s) :
    Row n D s (c*b) y g := by
  have hh : RangeProof.F n s ≤ n*Dcost n s := by
    unfold RangeProof.F RangeProof.D Dcost
    have p : 0 < 1+min ((n:ℝ)*s^2) (log n/s^2) := by positivity
    apply (mul_le_mul_of_nonneg_left (log_le_log p
      (add_le_add le_rfl (min_le_left _ _))) (show 0 ≤ (n:ℝ)/s^2 by positivity)).trans_eq
    ring
  obtain ⟨R,q,r,_⟩ := alg
  refine ⟨compare hc v lo (hh.trans hi),R,q.more ?_,?_⟩
  · have nn : 0 ≤ n*Dcost n s := by
      have : 0 ≤ log (1+n*s^2) := log_nonneg (le_add_of_nonneg_right (by positivity))
      unfold Dcost
      positivity
    linarith only [hi,nn]
  · rw [← g0]
    linarith only [r,show 0 ≤ s^(-(2:ℝ)/3)*log n by positivity]

#print axioms regime
#print axioms faster
end Rows
end
end Review

