import R5Blind
import R5Count

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)

open BinaryReduction.WholeWindow Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
variable [NeZero n] [NeZero z] {task : Task}


open MeasureTheory Paper01.ValueQueryModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : InputClass}

def realWin (ask : RuleB n) (R : ℕ) (L : Fin r) (s : ℝ) (task : Task)
    (out : Hist n → Output task n) (u : Bool) :=
  flag (Good (matrix (testCase C I W L task u)) s task (out (history ask R (testCase C I W L task u))))

theorem fixed_error (ask : RuleB n) (L : Fin r) (hL : L.val+1=r) (hR : R<2*r)
    (out : Hist n → Output task n) (B : ℕ) (u : Bool) :
    avg (fun I W => realWin C I W (capped ask B) R L s task out u) ≤
      avg (fun I W => simWin C I W (capped ask B) R L s task out u) +
      2*(n:ℝ)⁻¹*(z:ℝ)⁻¹*B := by
  apply le_trans _ (add_le_add le_rfl (capped_error C ask hR L hL (flavor task u) B))
  rw [←avg_add]
  apply avg_le
  intro I W
  by_cases h : diverged C I W (capped ask B) R L (flavor task u)
  · rw [flag_yes h]
    exact le_trans (show realWin C I W (capped ask B) R L s task out u ≤ 1 by
      unfold realWin flag;split <;> norm_num) (le_add_of_nonneg_left (flag_nn _))
  rw [flag_no h,add_zero]
  unfold diverged at h
  unfold realWin simWin testCase
  rw [not_ne_iff.mp h]

theorem sharp_core (fit : z^r ≤ n) (rp : 0<r)
    (sep : (r:ℝ)*s < 1) (tail : 2 ≤ (1-r*s)*z)
    (hq : 1 ≤ q) (cheap : 1000*q ≤ z)
    (alg : FirstReadAlgorithm (n:=n) μ D task s R (n*q)) : 2*r ≤ R := by
  by_contra! hR
  obtain ⟨C,leaf⟩ := buildLeaf (r:=r) (z:=z) (n:=n) (m:=1) (by simpa using fit)
  let L : Fin r := ⟨r-1,by omega⟩
  have hL : L.val+1=r := by dsimp [L];omega
  let A (i : Trial r n z) := testCase C i.1 i.2.1 L task i.2.2
  obtain ⟨ask,out,perf⟩ := firstRead_to_original μ alg
  have h (i) := perf (matrix (A i)) (binary_allowed D (binary _))
  let B := ⌈12*(n*q)⌉₊
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have zp : 0 < (z:ℝ) := by linarith
  have b : (B:ℝ) ≤ 13*(n*q) := by
    have nq : 1 ≤ n*q := one_le_mul_of_one_le_of_one_le np hq
    unfold B
    linarith [Nat.ceil_lt_add_one (show 0≤12*(n*q) by linarith)]
  have price : 2*(n:ℝ)⁻¹*(z:ℝ)⁻¹*B ≤ 1/32 := by
    have hn : 0 < (n:ℝ) := by linarith
    field_simp
    linarith only [b,mul_le_mul_of_nonneg_left cheap hn.le]
  have win : (7/12:ℝ) ≤ 1/2+1/32 := by
    apply RandomTransfer.average_after_capping μ ask (fun i c => bit (A i) c) R
      (fun i w tr => Good (matrix (A i)) s task (out w tr)) (n*q)
    · exact fun i => (h i).mcost
    · exact fun i => (h i).icost
    · exact fun i => (h i).cost
    · exact fun i => (h i).mwin
    · exact fun i => (h i).win
    intro w
    apply trial_count
    change avg (fun I W => realWin C I W (capped (ask w) B) R L s task (out w) false +
                   realWin C I W (capped (ask w) B) R L s task (out w) true) ≤ _
    rw [avg_add]
    have p := blind C (capped (ask w) B) L hL leaf sep tail hR (out w)
    rw [avg_add] at p
    linarith only [price,p,fixed_error (s:=s) C (ask w) L hL hR (out w) B false,
      fixed_error (s:=s) C (ask w) L hL hR (out w) B true]
  norm_num at win

#print axioms fixed_error
#print axioms sharp_core

end
end RoundBudget

