import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Exact powers suffice for a uniform polynomial cost bound when any
algorithm on a larger square can be restricted to a smaller square. -/
namespace Paper01.PairPowerExtend

theorem bracket {p K n : ℕ} (hp : 0 < p) (hn : (max K 1)^p ≤ n) :
    ∃ k, K ≤ k ∧ 0 < k ∧ k^p ≤ n ∧ n ≤ 2^p * k^p := by
  let k := Nat.nthRoot p n
  have lo : max K 1 ≤ k := (Nat.le_nthRoot_iff hp.ne').2 hn
  have bottom : k^p ≤ n := (Nat.le_nthRoot_iff hp.ne').1 (le_refl k)
  have top : n < (k+1)^p := Nat.lt_pow_nthRoot_add_one hp.ne' n
  have pos : 1 ≤ k := (le_max_right K 1).trans lo
  refine ⟨k, (le_max_left K 1).trans lo, pos, bottom, top.le.trans ?_⟩
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (by omega) p

theorem compare_cost {n k p : ℕ} {e c : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c)
    (bound : n ≤ 2^p * k^p) :
    c / ((2:ℝ)^p)^e * (n:ℝ)^e ≤ c * ((k^p:ℕ):ℝ)^e := by
  have hf : 0 < (2:ℝ)^p := by positivity
  have hfe : 0 < ((2:ℝ)^p)^e := Real.rpow_pos_of_pos hf _
  have h : (n:ℝ) ≤ (2:ℝ)^p * ((k^p:ℕ):ℝ) := by exact_mod_cast bound
  have h' := Real.rpow_le_rpow (Nat.cast_nonneg n) h he
  rw [Real.mul_rpow hf.le (Nat.cast_nonneg _)] at h'
  calc
    _ ≤ c / ((2:ℝ)^p)^e * (((2:ℝ)^p)^e * ((k^p:ℕ):ℝ)^e) :=
      mul_le_mul_of_nonneg_left h' (div_nonneg hc hfe.le)
    _ = _ := by field_simp

theorem extend {P : ℕ → ℝ → Prop} (down : ∀ {a b q}, 0 < a → a ≤ b → P b q → P a q)
    (e : ℝ) (he : 0 ≤ e) (p : ℕ) (hp : 0 < p)
    (powers : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℝ,
      P (k^p) q → c*((k^p:ℕ):ℝ)^e ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℝ, P n q → c*(n:ℝ)^e ≤ q := by
  obtain ⟨c,hc,K,cost⟩ := powers
  let factor : ℝ := (2:ℝ)^p
  have hf : 0 < factor := by dsimp [factor]; positivity
  have hfe : 0 < factor^e := Real.rpow_pos_of_pos hf _
  refine ⟨c/factor^e, div_pos hc hfe, (max K 1)^p, ?_⟩
  intro n hn q alg
  obtain ⟨k,hK,hk,small,big⟩ := bracket hp hn
  have restriction := down (Nat.pow_pos hk) small alg
  apply le_trans _ (cost k hK q restriction)
  exact compare_cost he hc.le big

#print axioms extend
end Paper01.PairPowerExtend
