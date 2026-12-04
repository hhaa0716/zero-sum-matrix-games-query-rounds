import GroupedPrivateAtom
import GroupedReadState
import DenseStageCausality

/-! For a fixed four-component private seed, each successive query batch
of a grouped iteration depends only on answers within the earlier batches.
Equalities are required only on the single path realised by the first input. -/
namespace Paper01.Upper.GroupedCoupleStep
open DenseStage GroupedTransition
noncomputable section

variable {n N k H R T L t : ℕ} [NeZero n] {A A' : Matrix n} {v δ : ℝ}
variable {st : GroupedPrefix.State n N k}

theorem parts (obs : GroupedReadState.Obs A A' st T v δ L t) (u : GroupedPrivateAtom.Seeds) :
    let w : GroupedKernel.Outcome n H N k := GroupedPrivateAtom.draw A (groupMap A T H v δ L st t) R
      (rowsAfter A T H R v δ L st t) v δ L u
    let w' : GroupedKernel.Outcome n H N k := GroupedPrivateAtom.draw A' (groupMap A' T H v δ L st t) R
      (rowsAfter A' T H R v δ L st t) v δ L u
    let survey := GroupedRoundQueries.survey (groupMap A T H v δ L st t) R w.1
    survey = GroupedRoundQueries.survey (groupMap A' T H v δ L st t) R w'.1 ∧
      (DenseStageCausality.Agree A A' survey → w.2.1 = w'.2.1 ∧
       (DenseStageCausality.Agree A A' (GroupedRoundQueries.cover w.2.1) → w = w')) := by
  intro w w' s
  let G := groupMap A T H v δ L st t
  let G' := groupMap A' T H v δ L st t
  let B := rowsAfter A T H R v δ L st t
  let B' := rowsAfter A' T H R v δ L st t
  have hg : G = G' := GroupedReadState.groups_eq obs
  have tags : w.1 = w'.1 := congrArg (fun gs => GroupedPrivateAtom.survey gs R u.1) hg
  refine ⟨congrArg₂ (fun gs q => GroupedRoundQueries.survey gs R q) hg tags, ?_⟩
  intro hs
  have oldRows : ∀ i ∈ B w.1, A i = A' i := GroupedReadState.rowsAfter_agree obs w.1 hs
  have hB : B w.1 = B' w'.1 :=
    (GroupedReadState.rowsAfter_eq (R:=R) obs w.1).trans (congrArg B' tags)
  have prior : DenseStateKernel.firstLaw A (B w.1) v L = DenseStateKernel.firstLaw A' (B' w'.1) v L :=
    (DenseStateKernel.firstLaw_agrees _ _ _ _ _ oldRows).trans (congrArg (fun b => DenseStateKernel.firstLaw A' b v L) hB)
  have covers : w.2.1 = w'.2.1 := congrArg (fun p => UniformBlocks.drawBlock N p u.2.1) prior
  refine ⟨covers,?_⟩
  intro hc
  have agree : ∀ i j, i ∈ B w.1 ∨ j ∈ Set.range w.2.1 → A i j = A' i j := by
    intro i j h
    rcases h with h | h
    · exact congrFun (oldRows i h) j
    · exact hc i j ((GroupedRoundQueries.mem_cover ..).2 h)
  have opt : DenseStateKernel.solver A (B w.1) v δ w.2.1 =
      DenseStateKernel.solver A' (B' w'.1) v δ w'.2.1 :=
    (DenseStateKernel.solver_agrees _ _ _ _ _ _ agree).trans
      (congrArg₂ (fun b c => DenseStateKernel.solver A' b v δ c) hB covers)
  have x : DenseStateKernel.rows A (B w.1) v δ w.2.1 =
      DenseStateKernel.rows A' (B' w'.1) v δ w'.2.1 :=
    congrArg (fun (r : RestrictedSolve.Result (Fin n) (Fin n)) => DenseStateKernel.asMix r.rows) opt
  have y : DenseStateKernel.cols A (B w.1) v δ w.2.1 =
      DenseStateKernel.cols A' (B' w'.1) v δ w'.2.1 :=
    congrArg (fun (r : RestrictedSolve.Result (Fin n) (Fin n)) => DenseStateKernel.asMix r.columns) opt
  exact Prod.ext tags (Prod.ext covers (Prod.ext
    (congrArg (fun p => UniformBlocks.drawBlock (k+1) p u.2.2.1) x)
    (congrArg (fun p => UniformBlocks.drawBlock (k+1) p u.2.2.2) y)))

#print axioms parts
end
end Paper01.Upper.GroupedCoupleStep

