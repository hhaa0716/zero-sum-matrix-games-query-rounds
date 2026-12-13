import RatioCompile
import RatioLists

/-! Theorem 8 with a single row and column in each round. This uses
    the exact pathwise task of the paper. No batched simulator, hidden
    stopping criterion or algorithm witness occurs as an assumption. -/
namespace Review.Manuscript.Direct
open Batch2 BinaryReduction.WholeWindow Complexity
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096
variable {n T : ℕ} [NeZero n] {s : ℝ}

theorem nontrivial_case [NeZero T] (D : InputClass) (hs : 0 < s) (hu : s < 1)
    (he : T = duration n s) (ht : T < n) :
    Exact n D s T (↑(min (n^2) (2*n*T))) := by
  obtain ⟨J,_,p,ok⟩ := lists_ok hs hu he ht
  exact compile (J:=J) D (mass_ok (J:=J) p) row col causal ok

/-- Both branches, including one complete read when T reaches n. -/
theorem precise (n : ℕ) [NeZero n] (D : InputClass) (hs : 0 < s) (hu : s < 1) :
    ∃ R : ℕ, R ≤ duration n s ∧
      Exact n D s R (↑(min (n^2) (2*n*duration n s))) := by
  by_cases ht : duration n s < n
  · have a := (comparison n hs hu ht).2.1
    let : NeZero (duration n s) := ⟨by
      intro e
      change (1:ℝ) ≤ (duration n s:ℝ) at a
      rw [e,Nat.cast_zero] at a
      norm_num at a⟩
    exact ⟨_,le_rfl,nontrivial_case D hs hu rfl ht⟩
  · have h := le_of_not_gt ht
    have hcap : n^2 ≤ 2*n*duration n s := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) h
    rw [min_eq_left hcap,Nat.cast_pow]
    exact ⟨1,(NeZero.one_le).trans h,everything D hs⟩

/-- Uniform joint query and round bounds, success probability at least
    3/4 on every allowed input in either matrix class. -/
theorem theorem8 (n : ℕ) [NeZero n] (D : InputClass) (hs : 0 < s) (hu : s < 1) :
    ∃ R : ℕ, (R:ℝ) ≤ 100000000002 * Dcost n s ∧
      Exact n D s R (200000000004 * n * Dcost n s) := by
  obtain ⟨R,hr,a⟩ := precise n D hs hu
  have hk := time_le n hs hu
  refine ⟨R,(Nat.cast_le.mpr hr).trans hk,a.more ?_⟩
  apply (Nat.cast_le.mpr (min_le_right _ _)).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n)]

#print axioms nontrivial_case
#print axioms precise
#print axioms theorem8
end
end Review.Manuscript.Direct