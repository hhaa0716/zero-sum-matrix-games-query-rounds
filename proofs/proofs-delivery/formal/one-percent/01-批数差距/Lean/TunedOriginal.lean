import TunedUpper
import CrossOptimal

/-! The tunable finite-horizon protocol as an algorithm in both original
tasks of section 10. The auxiliary precision and query constant can depend
on the requested slack, but do not depend on the input dimension. -/
namespace BinaryReduction.TunedOriginal

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.Upper Paper01.Upper.IntervalSolver MeasureTheory
open scoped Classical
noncomputable section

theorem paper01_tasks (n : ℕ) [NeZero n] (K : ℕ) (hK : 0<K)
    (s : ℝ) (slack : 1/(K:ℝ)<s) :
    let u := TunedUpper.aux K s
    let μ := CrossCoins.law n (CrossParameters.m n u)
    let Q := CrossParameters.Q n u
    NearModel.HasAlgorithm (n:=n) μ .value (s/2) (2*K+1) Q ∧
      NearModel.HasAlgorithm (n:=n) μ .gap s (2*K+1) Q := by
  let u := TunedUpper.aux K s
  let μ := CrossCoins.law n (CrossParameters.m n u)
  let Q := CrossParameters.Q n u
  obtain ⟨ask, read, cert⟩ := TunedUpper.complete n K hK s slack
  have marginal (A : MatrixInput n) (hA : NearModel.Binary A)
      (ev : Set (CrossMain.Seed n u))
      (incl : {z | CrossMain.Good A s (read z (observe ask (2*K+1) A z))} ⊆ ev) :
      SparseMatching.Performance μ ask (2*K+1) A Q ev := by
    have unit (i j : Fin n) : A i j ∈ Set.Icc (0:ℚ) 1 := by
      rcases hA i j with h | h <;> simp [h]
    have h := cert A unit
    exact CrossOriginalModel.performance_of_pathwise μ ask (2*K+1) A Q ev
      (fun z => (h.1 z).2) (h.2.trans (measureReal_mono incl))
  constructor
  · refine ⟨ask, fun z tr => (read z tr).value, fun A hA => marginal A hA _ ?_⟩
    exact fun _ hz => hz.1
  · refine ⟨ask, fun z tr =>
        (OutputMatch.lowerModelStrategy (read z tr).row, OutputMatch.lowerModelStrategy (read z tr).col),
      fun A hA => marginal A hA _ ?_⟩
    exact fun _ hz => hz.2

private abbrev tape (u : ℝ) (n : ℕ) :=
  CrossCoins.Coins (n.pred+1) (CrossParameters.m (n.pred+1) u)

private def tapes (u : ℝ) (n : ℕ) : Measure (tape u n) :=
  CrossCoins.law (n.pred+1) (CrossParameters.m (n.pred+1) u)

private theorem admissible_of_algorithms (u : ℝ) (hu : 0<u) (hu1 : u≤1)
    (t : NearModel.Task) (ε : ℝ) (R : ℕ)
    (runs : ∀ n : ℕ, [NeZero n] →
      NearModel.HasAlgorithm (n:=n) (CrossCoins.law n (CrossParameters.m n u)) t ε R
        (CrossParameters.Q n u)) : CrossOptimal.Admissible t ε R := by
  refine ⟨tape u, fun _ => inferInstance, tapes u, fun n => ?_,
    fun n => (CrossParameters.Q n u : ℝ), CrossParameters.nearlinear_budget u hu hu1, ?_⟩
  · unfold tapes
    infer_instance
  · intro n hn
    cases n with
    | zero => omega
    | succ d =>
      simpa only [tapes, Nat.pred_succ] using runs (d+1)

/-- Dimension-independent cap, fixed-precision near-linear cost in each
original task. The cap is available for every integer with strict slack. -/
theorem admissible (K : ℕ) (hK : 0<K) (s : ℝ) (slack : 1/(K:ℝ)<s) :
    CrossOptimal.Admissible .value (s/2) (2*K+1) ∧
      CrossOptimal.Admissible .gap s (2*K+1) := by
  let u := TunedUpper.aux K s
  have hu : 0<u := TunedUpper.aux_pos hK slack
  have hu1 : u≤1 := TunedUpper.aux_le_one K s
  exact ⟨admissible_of_algorithms u hu hu1 _ _ _ (fun n _ => (paper01_tasks n K hK s slack).1),
    admissible_of_algorithms u hu hu1 _ _ _ (fun n _ => (paper01_tasks n K hK s slack).2)⟩

/-- Nonreciprocal target means its inverse is not any natural number.
This is equivalent, for positive s, to the strict ceiling gap used here. -/
theorem strict_ceiling_slack {s : ℝ} (hs : 0<s) (hnon : ∀ z : ℕ, 1/s ≠ (z:ℝ)) :
    0<⌈1/s⌉₊ ∧ 1/(⌈1/s⌉₊:ℝ)<s := by
  have hceil : 1/s < (⌈1/s⌉₊ : ℝ) := lt_of_le_of_ne (Nat.le_ceil _) (hnon _)
  have hk : 0<⌈1/s⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr hs)
  have hk' : 0 < (⌈1/s⌉₊:ℝ) := by exact_mod_cast hk
  refine ⟨hk, (div_lt_iff₀ hk').2 ?_⟩
  simpa [mul_comm] using (div_lt_iff₀ hs).1 hceil

/-- For nonreciprocal targets, the fixed-s upper endpoint is only three
batches above the section 10 lower endpoint. -/
theorem nonreciprocal_window (s : ℝ) (hs : 0<s) (hs4 : s<1/4)
    (hnon : ∀ z : ℕ, 1/s ≠ (z:ℝ)) :
    (∃ r : ℕ, IsLeast {a | CrossOptimal.Admissible .value (s/2) a} r ∧
      2*⌈1/s⌉₊-2 ≤ r ∧ r ≤ 2*⌈1/s⌉₊+1) ∧
    (∃ r : ℕ, IsLeast {a | CrossOptimal.Admissible .gap s a} r ∧
      2*⌈1/s⌉₊-2 ≤ r ∧ r ≤ 2*⌈1/s⌉₊+1) := by
  obtain ⟨hk, slack⟩ := strict_ceiling_slack hs hnon
  obtain ⟨av, ag⟩ := admissible _ hk s slack
  obtain ⟨⟨rv, leastv, lv, _⟩, ⟨rg, leastg, lg, _⟩⟩ := CrossOptimal.five_batch_window s hs hs4
  exact ⟨⟨rv, leastv, lv, leastv.2 av⟩, ⟨rg, leastg, lg, leastg.2 ag⟩⟩

#print axioms paper01_tasks
#print axioms admissible
#print axioms nonreciprocal_window
end
end BinaryReduction.TunedOriginal
