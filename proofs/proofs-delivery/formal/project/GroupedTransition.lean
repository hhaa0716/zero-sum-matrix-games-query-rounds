import GroupedKernel
import GroupedPrefix

/-! A concrete update on grouped prefixes. Impossible survey addresses are
sanitized before writing or querying them; the probabilities use the same
post-survey row set as the local solver. -/
namespace Paper01.Upper.GroupedTransition
open Finset DenseStage
open scoped Classical BigOperators
noncomputable section
variable {n N k : ℕ} [NeZero n]

def groupMap (A : Matrix n) (T H : ℕ) (v δ : ℝ) (L : ℕ) (st : GroupedPrefix.State n N k)
    (t : ℕ) (h : Fin H) := GroupedPrefix.groups A st T v δ L t h

def sanitize (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ) (st : GroupedPrefix.State n N k)
    (t : ℕ) (q : GroupedSurveyCode.Tag n H) : GroupedPrefix.Code n H :=
  GroupedSurveyCode.readGroup (groupMap A T H v δ L st t) R q

def rowsAfter (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ) (st : GroupedPrefix.State n N k)
    (t : ℕ) (q : GroupedSurveyCode.Tag n H) : Set (Fin n) :=
  GroupedPrefix.selected st t (sanitize A T H R v δ L st t q)

def advance (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ) (st : GroupedPrefix.State n N k)
    (t : ℕ) (w : GroupedKernel.Outcome n H N k) : GroupedPrefix.State n N k :=
  GroupedPrefix.update t st (sanitize A T H R v δ L st t w.1, w.2)

def kernel (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L m : ℕ) (st : GroupedPrefix.State n N k)
    (t : ℕ) : GroupedKernel.Outcome n H N k → ℝ :=
  GroupedKernel.mass A (groupMap A T H v δ L st t) R (rowsAfter A T H R v δ L st t)
    st.tape v δ L m t

theorem nonneg (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L m : ℕ) (st : GroupedPrefix.State n N k)
    (t : ℕ) (w : GroupedKernel.Outcome n H N k) : 0 ≤ kernel A T H R v δ L m st t w :=
  GroupedKernel.mass_nonneg ..

theorem total (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L m : ℕ) (st : GroupedPrefix.State n N k)
    (t : ℕ) : ∑ w, kernel A T H R v δ L m st t w = 1 :=
  GroupedKernel.mass_total ..

omit [NeZero n] in
theorem good_next (A : Matrix n) (T H R : ℕ) (v δ η : ℝ) (L m : ℕ)
    (st : GroupedPrefix.State n N k) (t : ℕ) (ht : t < T)
    (prev : GroupedPrefix.validPrefix A st T H v δ η L m t)
    (w : GroupedKernel.Outcome n H N k)
    (good : GroupedKernel.Good A (groupMap A T H v δ L st t) R
      (rowsAfter A T H R v δ L st t) st.tape v δ η L m t w) :
    GroupedPrefix.validPrefix A (advance A T H R v δ L st t w) T H v δ η L m (t+1) :=
  GroupedPrefix.validPrefix_update A st T H v δ η L m t ht
    (sanitize A T H R v δ L st t w.1, w.2) prev good.1 good.2

theorem bad_next (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (T H R : ℕ) (v δ η ξ : ℝ) (L m : ℕ) (st : GroupedPrefix.State n N k)
    (t : ℕ) (ht : t < T) (prev : GroupedPrefix.validPrefix A st T H v δ η L m t)
    (hd : 0 < δ) (hη : 0 < η) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (rowCount : R = Paper01.DrawCounts.rowDraws n (Paper01.DrawCounts.netSize n δ) η ξ)
    (colCount : N = Paper01.DrawCounts.columnDraws n (Paper01.DrawCounts.netSize n δ) ((2:ℝ)^m) δ ξ)
    (empBudget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2) :
    ∑ w ∈ univ.filter (fun w : GroupedKernel.Outcome n H N k =>
        ¬ GroupedPrefix.validPrefix A (advance A T H R v δ L st t w) T H v δ η L m (t+1)),
      kernel A T H R v δ L m st t w ≤ ((H:ℝ)+3)*ξ := by
  apply le_trans _ (GroupedKernel.failure A hA (groupMap A T H v δ L st t) R
    (rowsAfter A T H R v δ L st t) st.tape v δ η ξ L m t hd hη hξ hξ'
    rowCount colCount empBudget)
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    obtain ⟨_, hw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, fun hg => hw (good_next A T H R v δ η L m st t ht prev w hg)⟩
  · exact fun w _ _ => nonneg A T H R v δ L m st t w

#print axioms bad_next
end
end Paper01.Upper.GroupedTransition
