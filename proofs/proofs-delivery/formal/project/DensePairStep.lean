import DenseStageCausality

/-! One-step observations for two payoff matrices whose sampled address
tapes may be different. The second set of sample addresses can depend on
the replies to the first set of addresses. -/

namespace Paper01.Upper.DensePairStep
open DenseStage DenseBasicTrace DenseStageCausality

variable {n N k : ℕ}

def Laws (A A' : Matrix n) (initial : Set (Fin n)) (h h' : Tape n N k)
    (v δ : ℝ) (L T : ℕ) : Prop :=
  ∀ t < T, branchRows A initial h v δ L t = branchRows A' initial h' v δ L t →
    RowAgree A A' (branchRows A initial h v δ L t) →
    h.covered t = h'.covered t ∧ (Agree A A' (coverBatch h t) →
      h.dualRows t = h'.dualRows t ∧ h.estimatedCols t = h'.estimatedCols t)

theorem cover_eq (h h' : Tape n N k) (t : ℕ) (hc : h.covered t = h'.covered t) :
    coverBatch h t = coverBatch h' t := by simp only [coverBatch, hc]

theorem empirical_eq (h h' : Tape n N k) (t : ℕ) (hr : h.dualRows t = h'.dualRows t)
    (he : h.estimatedCols t = h'.estimatedCols t) :
    empiricalBatch h t = empiricalBatch h' t := by simp only [empiricalBatch, hr, he]

theorem local_eq {A A' : Matrix n} {B : Set (Fin n)} (h h' : Tape n N k)
    (v δ : ℝ) (L t : ℕ) (hb : RowAgree A A' B) (hc : h.covered t = h'.covered t)
    (hr : h.dualRows t = h'.dualRows t) (he : h.estimatedCols t = h'.estimatedCols t)
    (bc : Agree A A' (coverBatch h t)) (be : Agree A A' (empiricalBatch h t)) :
    localData A B h v δ L t = localData A' B h' v δ L t := by
  calc
    _ = localData A' B h v δ L t := local_read_eq h v δ L t hb bc be
    _ = _ := by simp only [localData,hc,hr,he]

theorem colAnswer_eq {A A' : Matrix n} (initial : Set (Fin n)) (h h' : Tape n N k)
    (v δ : ℝ) (L t : ℕ)
    (prior : ∀ u<t, atStep A initial h v δ L u = atStep A' initial h' v δ L u) :
    colAnswer A initial h v δ L t = colAnswer A' initial h' v δ L t := by
  let d := atStep A initial h v δ L
  let d' := atStep A' initial h' v δ L
  have ys : (fun u : Fin t => (d u).opt.columns) = fun u : Fin t => (d' u).opt.columns :=
    funext fun u => congrArg (fun (a : Local n) => a.opt.columns) (prior _ u.isLt)
  have ws : (fun u : Fin t => (d u).opt.value) = fun u : Fin t => (d' u).opt.value :=
    funext fun u => congrArg (fun (a : Local n) => a.opt.value) (prior _ u.isLt)
  change InverseMix.denseMix _ _ _ _ = InverseMix.denseMix _ _ _ _
  rw [ys,ws]

end Paper01.Upper.DensePairStep
