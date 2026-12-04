import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Query arithmetic for the expanding row/column subgame. Initially at
most `seedSize` actions per side are known and at most `addSize` new actions
per side are retained in each of `T` rounds. A cached query is charged only
once. The probability and payoff analyses do not enter these bounds. -/
namespace BinaryReduction.CrossBudget

noncomputable def scale (n T L : ℕ) : ℝ := Real.sqrt ((T : ℝ) * n * L)
noncomputable def seedSize (n T L : ℕ) : ℕ := ⌈scale n T L⌉₊
noncomputable def addSize (n T L : ℕ) : ℕ :=
  ⌈(n : ℝ)*L / seedSize n T L⌉₊

private theorem scale_sq (n T L : ℕ) : (scale n T L)^2 = (T : ℝ)*n*L :=
  Real.sq_sqrt (by positivity)

private theorem scale_one {n T L : ℕ} (hn : 0 < n) (ht : 0 < T) (hl : 0 < L) :
    1 ≤ scale n T L := by
  have hprod : 0 < T*n*L := by positivity
  have hp : (1 : ℝ) ≤ (T : ℝ)*n*L := by exact_mod_cast hprod
  have hz : 0 ≤ scale n T L := Real.sqrt_nonneg _
  nlinarith [scale_sq n T L, sq_nonneg (scale n T L - 1)]

theorem seed_bounds {n T L : ℕ} (hn : 0 < n) (ht : 0 < T) (hl : 0 < L) :
    scale n T L ≤ (seedSize n T L : ℝ) ∧
      (seedSize n T L : ℝ) ≤ 2*scale n T L := by
  have h := scale_one hn ht hl
  exact ⟨Nat.le_ceil _, by
    have hc := Nat.ceil_lt_add_one (a := scale n T L) (by linarith)
    change (⌈scale n T L⌉₊ : ℝ) ≤ _
    linarith⟩

/-- The sample times the smallest declared exceptional set pays the
log-cardinality and confidence parameter used by the uniform hitting bound. -/
theorem coverage_product {n T L : ℕ} (hn : 0 < n) (ht : 0 < T) (hl : 0 < L) :
    (L : ℝ) ≤ (seedSize n T L : ℝ) * ((addSize n T L : ℝ)/n) := by
  have hm : 0 < (seedSize n T L : ℝ) :=
    lt_of_lt_of_le zero_lt_one ((scale_one hn ht hl).trans (seed_bounds hn ht hl).1)
  have hb : (n : ℝ)*L / seedSize n T L ≤ (addSize n T L : ℝ) := Nat.le_ceil _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc, le_div_iff₀ hn']
  nlinarith [(div_le_iff₀ hm).mp hb]

/-- The alternate full-table test used in the manuscript has no ceiling. -/
theorem full_threshold {n T L : ℕ} (full : n ≤ T*L) : n^2 ≤ T*n*L := by
  simpa [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    using Nat.mul_le_mul_left n full

/-- The threshold for a direct full table read already pays for that table. -/
theorem full_read_le {n T L : ℕ} (hn : 0 < n) (ht : 0 < T) (hl : 0 < L)
    (full : n ≤ seedSize n T L) : n^2 ≤ 4*T*n*L := by
  have h := (seed_bounds hn ht hl).2
  have h' : (n : ℝ) ≤ seedSize n T L := by exact_mod_cast full
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg n) (h'.trans h) 2
  have r : (n : ℝ)^2 ≤ 4*T*n*L := by nlinarith [scale_sq n T L]
  exact_mod_cast r

/-- In the proper subgame branch, the round count is at most nL. -/
theorem rounds_le_size {n T L : ℕ} (hn : 0 < n) (hl : 0 < L)
    (small : seedSize n T L < n) : T ≤ n*L := by
  have h : scale n T L ≤ (seedSize n T L : ℝ) := Nat.le_ceil _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have h' : (seedSize n T L : ℝ) < n := by exact_mod_cast small
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt (h.trans_lt h')) 2
  change (scale n T L)^2 ≤ (n : ℝ)^2 at hsq
  have hprod : (T : ℝ)*n ≤ (T : ℝ)*n*L := by
    simpa using mul_le_mul_of_nonneg_left hl' (show (0 : ℝ) ≤ (T : ℝ)*n by positivity)
  have htn : (T : ℝ) ≤ n := by
    apply (le_of_mul_le_mul_right ?_ hn')
    nlinarith [scale_sq n T L]
  have hnL : (n : ℝ) ≤ (n : ℝ)*L := by
    simpa using mul_le_mul_of_nonneg_left hl' hn'.le
  exact_mod_cast htn.trans hnL

/-- Budget for all entries in the final retained rectangle. -/
theorem retained_square {n T L : ℕ} (hn : 0 < n) (ht : 0 < T) (hl : 0 < L)
    (hT : T ≤ n*L) :
    (seedSize n T L + T * addSize n T L)^2 ≤ 16*T*n*L := by
  let z := scale n T L
  let m := seedSize n T L
  let b := addSize n T L
  have hzone : 1 ≤ z := scale_one hn ht hl
  obtain ⟨hmlo, hmhi⟩ := seed_bounds hn ht hl
  change z ≤ (m : ℝ) at hmlo
  change (m : ℝ) ≤ 2*z at hmhi
  have hmp : 0 < (m : ℝ) := by linarith
  have hzp : 0 ≤ z := by linarith
  have hrs : z^2 = (T : ℝ)*n*L := scale_sq n T L
  have ht' : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have htL : (T : ℝ) ≤ (n : ℝ)*L := by exact_mod_cast hT
  have htz : (T : ℝ) ≤ z := by
    nlinarith [mul_le_mul_of_nonneg_left htL ht', sq_nonneg ((T : ℝ)-z)]
  have hb : (b : ℝ) ≤ (n : ℝ)*L/m+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hzprod : z^2 ≤ z*(m : ℝ) := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hmlo hzp
  have hfrac : (T : ℝ)*((n : ℝ)*L/m) ≤ z := by
    rw [← mul_div_assoc, div_le_iff₀ hmp]
    nlinarith
  have hsum : (m : ℝ)+(T : ℝ)*b ≤ 4*z := by
    nlinarith [mul_le_mul_of_nonneg_left hb ht']
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ)+(T : ℝ)*b) hsum 2
  have r : ((m : ℝ)+(T : ℝ)*b)^2 ≤ 16*T*n*L := by nlinarith
  exact_mod_cast r

/-- All cached subgame entries and the unshared line samples in all rounds. -/
theorem total_cost {n T L : ℕ} (k : ℕ) (hn : 0 < n) (ht : 0 < T) (hl : 0 < L)
    (small : seedSize n T L < n) :
    (seedSize n T L + T * addSize n T L)^2 + 2*n*k*T ≤ n*T*(16*L+2*k) := by
  have h := retained_square hn ht hl (rounds_le_size hn hl small)
  calc
    _ ≤ 16*T*n*L + 2*n*k*T := Nat.add_le_add_right h _
    _ = _ := by ring

/-- Same cost when the decision to use the subgame is based on T L < n. -/
theorem total_below_threshold {n T L : ℕ} (k : ℕ)
    (hn : 0 < n) (ht : 0 < T) (hl : 0 < L) (small : T*L < n) :
    (seedSize n T L + T * addSize n T L)^2 + 2*n*k*T ≤ n*T*(16*L+2*k) := by
  have aux (t : ℕ) : t ≤ t*L := by
    simpa using Nat.mul_le_mul_left t hl
  have hT : T ≤ n*L := (aux T).trans ((le_of_lt small).trans (aux n))
  calc
    _ ≤ 16*T*n*L + 2*n*k*T := Nat.add_le_add_right (retained_square hn ht hl hT) _
    _ = _ := by ring

#print axioms full_read_le
#print axioms total_cost
#print axioms coverage_product
#print axioms total_below_threshold
end BinaryReduction.CrossBudget
