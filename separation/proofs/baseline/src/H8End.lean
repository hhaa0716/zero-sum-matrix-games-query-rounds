import H8Count
import C5Rates

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

theorem hidden_zeros (hs : 0<s) (hu : s<1) (h : Admissible n D .value s Q) :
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
  obtain ⟨Ω,meas,μ,pr,alg⟩ := toValue h
  let := meas
  let := pr
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)])
    (Matched.Rare.hidden j a alg)

theorem micro {P : Family} (h : Between P) (D : InputClass) (n : ℕ) [NeZero n]
    {s C : ℝ} (hs : 0<s) (hu : s<1) (hc : 1≤C) (scale : (n:ℝ)*s ≤ C) :
    (n:ℝ)^2/(36*C) ≤ optimum P n D .value s ∧ optimum P n D .value s ≤ (n:ℝ)^2 := by
  have lo : ∀ q, Admissible n D .value s q → (n:ℝ)^2/(36*C) ≤ q := by
    intro q alg
    have cp : 0<C := by linarith
    have e : (n:ℝ)/C ≤ min (n:ℝ) (1/s) :=
      le_min (div_le_self (Nat.cast_nonneg n) hc) ((div_le_div_iff₀ cp hs).mpr (by linarith))
    apply le_trans _ (hidden_zeros hs hu alg)
    apply le_trans _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)) (by norm_num : (0:ℝ)≤36))
    exact le_of_eq (by field_simp)
  exact ⟨opt_lower h hs lo,opt_upper h ⟨_,lo⟩ (complete D .value hs)⟩

#print axioms hidden_zeros
#print axioms micro
end
end Complexity

