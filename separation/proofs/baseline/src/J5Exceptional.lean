import J5Wide
import H8End
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

open MeasureTheory
variable {s Q : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NeZero n]

theorem initial (hs : 0<s) (hu : s<1) (alg : Estimator n μ s Q) :
    (n:ℝ)*min (n:ℝ) (1/s)/36 ≤ Q := by
  let k := ⌈1/s⌉₊
  have h1 : (1:ℝ) < 1/s := (lt_div_iff₀ hs).mpr (by linarith)
  have ge : 1/s ≤ (k:ℝ) := Nat.le_ceil _
  have hk : 1<k := by exact_mod_cast h1.trans_le ge
  have small : (k:ℝ) < 1/s+1 := Nat.ceil_lt_add_one (by positivity)
  let m := min n (k-1)
  have n1 : 1≤n := NeZero.one_le
  have hm : 1≤m := by unfold m;omega
  have hmk : m≤k-1 := min_le_right ..
  have mn : m≤n := min_le_left ..
  have p : (0:ℝ)<m := by exact_mod_cast hm
  have u : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1≤k by omega)
  have a : s < 1/(m:ℝ) := (lt_div_iff₀ p).mpr
    (by linarith [(lt_div_iff₀ hs).mp (show (m:ℝ) < 1/s by linarith)])
  have b : min (n:ℝ) (1/s) ≤ 2*(m:ℝ) := by
    rcases min_choice n (k-1) with e | e
    · have q : (m:ℝ) = n := by exact_mod_cast (show m=n from e)
      exact (min_le_left ..).trans (by linarith)
    · have q : (k:ℝ) = m+1 := by exact_mod_cast (show k=m+1 by change m=k-1 at e;omega)
      exact (min_le_right ..).trans (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  let j : Fin m ↪ Fin n := ⟨Fin.castLE mn,Fin.castLE_injective _⟩
  let : NeZero m := ⟨by omega⟩
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)])
    (Matched.Rare.hidden j a alg)


def D (n : ℕ) (s : ℝ) :=
  min (n:ℝ) (min (1/s^2) (√(log (2+n*s))/s))

theorem value (hs : 0<s) (hu : s<1) (alg : Estimator n μ s Q) :
    (n:ℝ)*D n s/10^23 ≤ Q := by
  let d := D n s
  have dn : d ≤ n := min_le_left .. 
  have ds : d ≤ 1/s^2 := (min_le_right ..).trans (min_le_left ..)
  have dl : d ≤ √(log (2+n*s))/s := (min_le_right ..).trans (min_le_right ..)
  have dp : 0 ≤ d := by unfold d D;positivity
  by_cases large : 1000000 ≤ s*d
  · refine wide hs hu large (by nlinarith) ?_ ?_ alg
    · linarith only [(le_div_iff₀ (by positivity)).mp ds]
    · have p : 0 ≤ log (2+n*s) := log_nonneg (by linarith [show 0 ≤ (n:ℝ)*s by positivity])
      have x := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hs).mp dl) 2
      rw [Real.sq_sqrt p] at x
      linarith
  have a : d ≤ 1000000 * min (n:ℝ) (1/s) := by
    rcases min_choice (n:ℝ) (1/s) with e|e
    · rw [e];linarith
    · rw [e,mul_one_div,le_div_iff₀ hs];linarith
  have b := initial hs hu alg
  change (n:ℝ)*d/10^23 ≤ Q
  linarith only [b,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n),
    show 0 ≤ (n:ℝ)*d by positivity]

theorem stopping (hs : 0<s) (hu : s<1) (alg : Halting n μ s Q) :
    (n:ℝ)*D n s/10^23 ≤ Q := value hs hu (halting alg)

#print axioms value
#print axioms stopping
end
end J5Hard

namespace Complexity
open BinaryReduction.WholeWindow Real
noncomputable section

theorem exceptional {P : Family} (h : Between P) (D : InputClass) (n : ℕ) [NeZero n]
    {s : ℝ} (hs : 0<s) (hu : s<1) :
    (n:ℝ)*min (n:ℝ) (min (1/s^2) (√(log (2+n*s))/s))/10^23 ≤
      optimum P n D .value s := by
  refine opt_lower h hs ?_
  intro Q alg
  obtain ⟨Ω,m,μ,p,a⟩ := toValue alg
  let := m
  let := p
  exact J5Hard.value hs hu a

#print axioms exceptional
end
end Complexity