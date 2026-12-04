import FrontFeasible
import FrontCoarsePay
import FrontCoarseCount

/-! With no observations the decoder has one output per private tape.
Arbitrarily many marked-row games prevent that output from succeeding on
every binary input at any fixed gap smaller than one. -/
namespace Paper01.FrontAllPrecision

open BinaryReduction.WholeWindow MeasureTheory HiddenPath.CoinAveraging Finset
open FrontRates FrontCoarsePay
open scoped Classical
universe u
noncomputable section

private def projected {n : ℕ} (t : Task) : Output t n → ℝ :=
  match t with
  | .value => id
  | .gap => fun _ => 0
  | .both => Prod.fst

private theorem value_ok {n : ℕ} [NeZero n] {t : Task} (uses : t = .value ∨ t = .both)
    (A : ValueQueryModel.MatrixInput n) {s : ℝ} (z : Output t n) (ok : Good A s t z) :
    NearModel.Good A (s/2) .value (projected t z) := by
  rcases uses with rfl | rfl
  · exact ok
  · exact ok.1

private theorem value_impossible {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D : InputClass} {t : Task} {s q : ℝ} (hs : s<1)
    (uses : t = .value ∨ t = .both) (alg : HasAlgorithm (n:=1) μ D t s 0 q) : False := by
  classical
  obtain ⟨ask,out,perf⟩ := alg
  let E (b : Bool) : Set Ω := {z | Good (constBoard 1 b) s t (out z [])}
  have hp (b : Bool) := perf (constBoard 1 b) (binary_allowed D (const_binary 1 b))
  have dis (z : Ω) (hz : z ∈ E false) (hz' : z ∈ E true) : False :=
    value_separate hs (value_ok uses _ _ hz) (value_ok uses _ _ hz')
  apply FrontCoarseCount.contradiction μ E (fun b => (hp b).mwin) (fun b => (hp b).win)
    (L := 1) _ (by norm_num)
  intro z
  have units : successCount E z ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    cases i <;> cases j
    · rfl
    · exact (dis z hi' hj').elim
    · exact (dis z hj' hi').elim
    · rfl
  exact_mod_cast units

private theorem gap_impossible {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {D : InputClass} {s q : ℝ}
    (hs : s<1) (big : 3/(1-s)<(n:ℝ)) (alg : HasAlgorithm (n:=n) μ D .gap s 0 q) : False := by
  classical
  obtain ⟨ask,out,perf⟩ := alg
  let E (i : Fin n) : Set Ω := {z | Good (rowBoard i) s .gap (out z [])}
  have hp (i : Fin n) := perf (rowBoard i) (binary_allowed D (row_binary i))
  have positive : 0 < 1-s := sub_pos.mpr hs
  apply FrontCoarseCount.contradiction μ E (fun i => (hp i).mwin) (fun i => (hp i).win)
    (L := 1/(1-s))
  · intro z
    let S := univ.filter (fun i => z ∈ E i)
    let x := (out z []).1
    have point (i : Fin n) (hi : i ∈ S) : 1-s ≤ x.weight i :=
      row_weight i _ _ (mem_filter.mp hi).2
    have total : ∑ i ∈ S, x.weight i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => x.nonneg i)).trans_eq x.total
    have h := (sum_le_sum (s:=S) point).trans total
    simp only [sum_const, nsmul_eq_mul] at h
    exact (le_div_iff₀ positive).mpr h
  · rw [Fintype.card_fin]
    apply (div_lt_iff₀ positive).mpr
    linarith only [(div_lt_iff₀ positive).mp big]

/-- Positivity holds for both classes on every private probability space,
without any asymptotic query budget assumption. -/
theorem family_positive {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (D : InputClass) (t : Task) {s : ℝ} (hs : s<1)
    (R : ℕ) (q : ℕ → ℝ) (fam : Family μ D t s R q) : 0<R := by
  by_contra! hz
  obtain rfl : R=0 := by omega
  cases t with
  | value => exact value_impossible (μ 1) hs (Or.inl rfl) (fam 1 (by decide))
  | both => exact value_impossible (μ 1) hs (Or.inr rfl) (fam 1 (by decide))
  | gap =>
    obtain ⟨n,big⟩ := exists_nat_gt (3/(1-s))
    have p : 0 < 3/(1-s) := div_pos (by norm_num) (sub_pos.mpr hs)
    have hn : 0 < n := by exact_mod_cast p.trans big
    let : NeZero n := ⟨hn.ne'⟩
    exact gap_impossible (μ n) hs big (fam n hn)

end
end Paper01.FrontAllPrecision
