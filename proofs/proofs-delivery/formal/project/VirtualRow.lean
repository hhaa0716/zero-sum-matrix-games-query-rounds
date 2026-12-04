import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 6: replacement of the virtual row by an actual strategy. The
top-row set may contain ties. Only its cardinality and its baseline floor
enter the payoff proof. All results work over both the rationals and reals. -/

namespace Paper01.Upper.VirtualRow

section TopRows

variable {I K : Type*} [DecidableEq I] [LinearOrder K]

/-- Repeatedly taking a maximum selects M largest elements, including ties. -/
private theorem topRowsAux (b : I → K) (M : ℕ) (pool : Finset I) (hM : M ≤ pool.card) :
    ∃ top ⊆ pool, top.card = M ∧ ∀ i ∈ top, ∀ j ∈ pool, j ∉ top → b j ≤ b i := by
  induction M generalizing pool with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ M ih =>
    have hne : pool.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hr, hmax⟩ := pool.exists_max_image b hne
    have hcard : (pool.erase r).card = pool.card - 1 := Finset.card_erase_of_mem hr
    obtain ⟨S, hS, hc, htop⟩ := ih (pool.erase r) (by omega)
    have hrS : r ∉ S := fun hr' => Finset.notMem_erase r pool (hS hr')
    refine ⟨insert r S, Finset.insert_subset hr (hS.trans (Finset.erase_subset _ _)),
      by simp [hrS, hc], ?_⟩
    intro i hi j hj hjne
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact hmax j hj
    · have hno : j ≠ r ∧ j ∉ S := by simpa using hjne
      exact htop i hmem j (Finset.mem_erase.mpr ⟨hno.1, hj⟩) hno.2

/-- The M-th largest baseline is attained, and the algorithm must fetch
strictly fewer than M complete high-baseline rows, including ties. -/
theorem top_rows_threshold [Fintype I] (b : I → K) (M : ℕ)
    (hM : 0 < M) (hfits : M ≤ Fintype.card I) :
    ∃ (S : Finset I) (t : K), S.card = M ∧ (∀ i ∈ S, t ≤ b i) ∧
      (∀ i ∉ S, b i ≤ t) ∧ (Finset.univ.filter (fun i => t < b i)).card < M := by
  classical
  obtain ⟨S, _, hc, htop⟩ := topRowsAux b M Finset.univ (by simpa using hfits)
  have hne : S.Nonempty := Finset.card_pos.mp (hc.symm ▸ hM)
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image b hne
  have hout (i : I) (hi : i ∉ S) := htop m hm i (Finset.mem_univ _) hi
  refine ⟨S, b m, hc, hmin, hout, ?_⟩
  have inc : Finset.univ.filter (fun i => b m < b i) ⊆ S.erase m := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    refine Finset.mem_erase.mpr ⟨fun e => ?_, ?_⟩
    · subst i
      exact (lt_irrefl _ hlt)
    · by_contra hnot
      exact (not_lt_of_ge (hout i hnot)) hlt
  have hh := Finset.card_le_card inc
  rw [Finset.card_erase_of_mem hm, hc] at hh
  omega

end TopRows

variable {I J K : Type*} [Fintype I] [DecidableEq I]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The uniform weights on a finite set of genuine rows. -/
def uniform (S : Finset I) (i : I) : K :=
  if i ∈ S then (S.card : K)⁻¹ else 0

omit [Fintype I] in
theorem uniform_nonneg (S : Finset I) (i : I) : 0 ≤ uniform (K := K) S i := by
  unfold uniform
  split_ifs <;> positivity

theorem uniform_sum (S : Finset I) (hS : S.Nonempty) : (∑ i, uniform S i : K) = 1 := by
  have hc : (S.card : K) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp [uniform, hc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem uniform_payoff (S : Finset I) (f : I → K) :
    ∑ i, uniform S i * f i = (S.card : K)⁻¹ * ∑ i ∈ S, f i := by
  simp [uniform, ite_mul, Finset.mul_sum]

/-- Every real column has at most d exceptions over *all* rows. Thus the
loss on a uniform draw from the top M rows is at most U*d/M. -/
theorem replace_column (S : Finset I) (hS : S.Nonempty)
    (b : I → K) (c : J → K) (E : I → J → K) (A : I → J → K)
    (d : ℕ) (U t : K) (hU : 0 ≤ U)
    (hA : ∀ i j, A i j = b i + c j + E i j)
    (ht : ∀ i ∈ S, t ≤ b i)
    (hE : ∀ i j, -U ≤ E i j)
    (degree : ∀ j, (Finset.univ.filter (fun i => E i j ≠ 0)).card ≤ d)
    (j : J) :
    t + c j - U * d / S.card ≤ ∑ i, uniform S i * A i j := by
  classical
  let bad := S.filter (fun i => E i j ≠ 0)
  have hsub : bad ⊆ Finset.univ.filter (fun i => E i j ≠ 0) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  have hc : (bad.card : K) ≤ d := by exact_mod_cast (Finset.card_le_card hsub).trans (degree j)
  have err : -(U * d) ≤ ∑ i ∈ S, E i j := calc
    -(U * d) ≤ (bad.card : K) * (-U) := by nlinarith [mul_le_mul_of_nonneg_right hc hU]
    _ = ∑ _i ∈ bad, -U := by simp
    _ ≤ ∑ i ∈ bad, E i j := Finset.sum_le_sum (fun i _ => hE i j)
    _ = ∑ i ∈ S, E i j := by simp [bad, Finset.sum_filter_ne_zero]
  have base : (S.card : K) * (t + c j) ≤ ∑ i ∈ S, (b i + c j) := calc
    _ = ∑ _i ∈ S, (t + c j) := by simp [mul_add]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => by linarith [ht i hi])
  have hpos : 0 < (S.card : K) := by exact_mod_cast hS.card_pos
  have htotal : (S.card : K) * (t + c j) - U * d ≤ ∑ i ∈ S, A i j := by
    simp_rw [hA, Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib] at base
    linarith
  rw [uniform_payoff, ← div_eq_inv_mul, le_div_iff₀ hpos]
  field_simp [hpos.ne']
  linarith

/-- Redistribute the virtual mass across real rows without changing the
remaining real weights. The resulting row strategy is normalized. -/
def redistribute (S : Finset I) (realWeight : I → K) (virtualWeight : K) (i : I) : K :=
  realWeight i + virtualWeight * uniform S i

theorem redistribute_strategy (S : Finset I) (hS : S.Nonempty)
    (x : I → K) (w : K) (hx : ∀ i, 0 ≤ x i) (hw : 0 ≤ w) (total : (∑ i, x i) + w = 1) :
    (∀ i, 0 ≤ redistribute S x w i) ∧ ∑ i, redistribute S x w i = 1 := by
  constructor
  · exact fun i => add_nonneg (hx i) (mul_nonneg hw (uniform_nonneg S i))
  · simp only [redistribute, Finset.sum_add_distrib, ← Finset.mul_sum, uniform_sum S hS,
      mul_one]
    exact total

/-- Any certificate for the enlarged game with a virtual row loses at most
the uniform substitution error, including mixed certificates. -/
theorem redistribute_secures (S : Finset I)
    (x : I → K) (w v ε : K) (A : I → J → K) (V : J → K)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hε : 0 ≤ ε)
    (certificate : ∀ j, v ≤ (∑ i, x i * A i j) + w * V j)
    (substitution : ∀ j, V j - ε ≤ ∑ i, uniform S i * A i j) :
    ∀ j, v - ε ≤ ∑ i, redistribute S x w i * A i j := by
  intro j
  simp only [redistribute, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [certificate j, mul_le_mul_of_nonneg_left (substitution j) hw,
    mul_le_mul_of_nonneg_right hw1 hε]

end Paper01.Upper.VirtualRow
