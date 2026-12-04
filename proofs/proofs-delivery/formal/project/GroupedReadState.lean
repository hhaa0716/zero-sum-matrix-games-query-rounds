import GroupedTransition
import GroupedRoundQueries
import GroupedStageAnswer

/-! A pathwise observation invariant for the three-batch grouped round.
Every comparison concerns actual matrix rows or columns already read on that
path. It applies to all outcomes of the sampling alphabet. -/
namespace Paper01.Upper.GroupedReadState
open Finset DenseStage GroupedTransition
open scoped Classical
noncomputable section
variable {n N k H R T L t : ℕ} {A A' : Matrix n} {v δ : ℝ}
variable {st : GroupedPrefix.State n N k}

structure Obs (A A' : Matrix n) (st : GroupedPrefix.State n N k) (T : ℕ)
    (v δ : ℝ) (L t : ℕ) : Prop where
  survey : ∀ u < t, ∀ h i, i ∈ st.draws u h → A i = A' i
  dual : ∀ u < t, ∀ r, A (st.tape.dualRows u r) = A' (st.tape.dualRows u r)
  data : ∀ u < t, GroupedTrial.data A st.tape st.draws T v δ L u =
    GroupedTrial.data A' st.tape st.draws T v δ L u

theorem obs_zero (A A' : Matrix n) (st : GroupedPrefix.State n N k) (T : ℕ)
    (v δ : ℝ) (L : ℕ) : Obs A A' st T v δ L 0 :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem groups_eq (obs : Obs A A' st T v δ L t) :
    groupMap A T H v δ L st t = groupMap A' T H v δ L st t := by
  funext h
  unfold groupMap GroupedPrefix.groups GroupMarks.group
  apply filter_congr
  intro i _
  rw [GroupedPrefix.tally_before _ (GroupedTrial.marks (GroupedTrial.data A' st.tape st.draws T v δ L) v δ) t
    (fun u hu => by simp only [GroupedTrial.marks, obs.data u hu]) i]

theorem rowsAfter_eq (obs : Obs A A' st T v δ L t) (q : GroupedSurveyCode.Tag n H) :
    rowsAfter A T H R v δ L st t q = rowsAfter A' T H R v δ L st t q := by
  simp only [rowsAfter, sanitize, groups_eq (H := H) obs]

theorem rowsAfter_agree (obs : Obs A A' st T v δ L t) (q : GroupedSurveyCode.Tag n H)
    (hs : ∀ i j, (i,j) ∈ GroupedRoundQueries.survey (groupMap A T H v δ L st t) R q → A i j=A' i j) :
    ∀ i ∈ rowsAfter A T H R v δ L st t q, A i = A' i := by
  intro i hi
  rcases hi with ⟨u,hu,h,hi⟩ | ⟨u,hu,r,hr⟩ | ⟨h,hi⟩
  · exact obs.survey u hu h i hi
  · rw [← hr]
    exact obs.dual u hu r
  · exact funext (fun j => hs i j ((GroupedRoundQueries.mem_survey ..).2 ⟨h,hi⟩))

theorem advance_eq (obs : Obs A A' st T v δ L t) (w : GroupedKernel.Outcome n H N k) :
    GroupedTransition.advance A T H R v δ L st t w = GroupedTransition.advance A' T H R v δ L st t w := by
  simp only [GroupedTransition.advance, sanitize, groups_eq (H := H) obs]

theorem extend_obs (obs : Obs A A' st T v δ L t) (ht : t<T) (w : GroupedKernel.Outcome n H N k)
    (hs : ∀ i j, (i,j) ∈ GroupedRoundQueries.survey (groupMap A T H v δ L st t) R w.1 → A i j=A' i j)
    (hc : ∀ i j, (i,j) ∈ GroupedRoundQueries.cover w.2.1 → A i j=A' i j)
    (he : ∀ i j, (i,j) ∈ GroupedRoundQueries.empirical w.2.2.1 w.2.2.2 → A i j=A' i j) :
    Obs A A' (GroupedTransition.advance A T H R v δ L st t w) T v δ L (t+1) := by
  let a : GroupedPrefix.Atom n N k H := (sanitize A T H R v δ L st t w.1, w.2)
  change Obs A A' (GroupedPrefix.update t st a) T v δ L (t+1)
  have current := rowsAfter_agree obs w.1 hs
  constructor
  · intro u hu h i hi
    rcases (Nat.lt_succ_iff.mp hu).lt_or_eq with hlt | rfl
    · exact obs.survey u hlt h i (by simpa [GroupedPrefix.update, hlt.ne] using hi)
    · by_cases hh : h < H
      · have hm : i ∈ a.1 ⟨h,hh⟩ := by simpa [GroupedPrefix.update,GroupedPrefix.extend,hh] using hi
        exact current i (Or.inr (Or.inr ⟨⟨h,hh⟩,hm⟩))
      · simp [GroupedPrefix.update,GroupedPrefix.extend,hh] at hi
  · intro u hu r
    rcases (Nat.lt_succ_iff.mp hu).lt_or_eq with hlt | rfl
    · simpa [GroupedPrefix.update, DensePrefix.write, hlt.ne] using obs.dual u hlt r
    · change A ((DensePrefix.write u st.tape a.2).dualRows u r) =
        A' ((DensePrefix.write u st.tape a.2).dualRows u r)
      rw [DensePrefix.write_dualRows_self]
      exact funext fun j => he _ j ((GroupedRoundQueries.mem_empirical ..).2 (Or.inl ⟨r,rfl⟩))
  · intro u hu
    rcases (Nat.lt_succ_iff.mp hu).lt_or_eq with hlt | rfl
    · simpa only [GroupedPrefix.data_before A st T v δ L t a hlt,
        GroupedPrefix.data_before A' st T v δ L t a hlt] using obs.data u hlt
    · simp only [GroupedTrial.data, GroupedPrefix.rows_now st T u ht a]
      apply localData_agrees
      intro i j hj
      rcases hj with h | ⟨r,hr⟩ | ⟨r,hr⟩
      · exact congrFun (current i h) j
      · apply hc i j
        apply (GroupedRoundQueries.mem_cover ..).2
        exact ⟨r,by simpa [GroupedPrefix.update,DensePrefix.write,a] using hr⟩
      · apply he i j
        apply (GroupedRoundQueries.mem_empirical ..).2
        exact Or.inr ⟨r,by simpa [GroupedPrefix.update,DensePrefix.write,a] using hr⟩

theorem pathReply_eq (obs : Obs A A' st T v δ L T) :
    GroupedStageAnswer.pathReply A st.tape st.draws v δ L T =
      GroupedStageAnswer.pathReply A' st.tape st.draws v δ L T := by
  let B := GroupedTrial.rows st.tape st.draws T T
  have row (i : Fin n) (hi : i ∈ B) : A i = A' i := by
    rcases hi with ⟨u,_,hu,h,hi⟩ | ⟨u,hu,r,hr⟩
    · exact obs.survey u hu h i hi
    · rw [← hr]
      exact obs.dual u hu r
  have feq := (RestrictedSolve.observed_problem B (∅ : Set (Fin n)) v
    (fun i j h => by rcases h with h | h; exact congrFun (row i h) j; exact False.elim h)).2
  have req := RowSelector.rowPick_agrees B v (fun i hi j => congrFun (row i hi) j)
  let d (M : Matrix n) := GroupedTrial.data M st.tape st.draws T v δ L
  have cs : (fun u : Fin T => ((d A) u).opt.columns) = (fun u : Fin T => ((d A') u).opt.columns) :=
    funext fun u => congrArg (fun z : Local n => z.opt.columns) (obs.data u u.isLt)
  have vs : (fun u : Fin T => ((d A) u).opt.value) = (fun u : Fin T => ((d A') u).opt.value) :=
    funext fun u => congrArg (fun z : Local n => z.opt.value) (obs.data u u.isLt)
  have cols : GroupedTrial.column A st.tape st.draws T v δ L = GroupedTrial.column A' st.tape st.draws T v δ L := by
    exact congrArg₂ (fun ys ws => InverseMix.denseMix ys ws v δ) cs vs
  unfold GroupedStageAnswer.pathReply
  dsimp only
  change (if (RestrictedSolve.feasible A B v).Nonempty then _ else _) =
    (if (RestrictedSolve.feasible A' B v).Nonempty then _ else _)
  rw [feq, req, cols]

#print axioms extend_obs
#print axioms pathReply_eq

end
end Paper01.Upper.GroupedReadState


