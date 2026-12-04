import GapNoiseTree

/-! Chronological indexing of the estimator's newest-first record trees. -/
noncomputable section
namespace Paper01.GapThresholdHistory
open scoped BigOperators
variable {β : Type*}

/-- The prefix before the indicated stage and its observed record. -/
def edgeAt : (h : List β) → Fin h.length → List β × β
  | [], t => Fin.elim0 t
  | a::r, t => Fin.lastCases (r,a) (edgeAt r) t

@[simp] theorem edge_last (a : β) (r : List β) :
    edgeAt (a::r) (Fin.last r.length) = (r,a) := by simp [edgeAt]

@[simp] theorem edge_prev (a : β) (r : List β) (t : Fin r.length) :
    edgeAt (a::r) t.castSucc = edgeAt r t := by simp [edgeAt]

theorem edge_len (h : List β) (t : Fin h.length) : (edgeAt h t).1.length = t.val := by
  induction h with
  | nil => exact Fin.elim0 t
  | cons a r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) t
    · simp
    · simpa using ih j

theorem sum_edges (h : List β) (f : List β → β → ℝ) :
    ∑ t : Fin h.length, f (edgeAt h t).1 (edgeAt h t).2 = GapNoiseTree.acc f h := by
  induction h with
  | nil => simp [GapNoiseTree.acc]
  | cons a r ih =>
    change (∑ t : Fin (r.length+1), f (edgeAt (a::r) t).1 (edgeAt (a::r) t).2) = _
    rw [Fin.sum_univ_castSucc]
    simp only [edge_prev,edge_last,GapNoiseTree.acc,ih]

#print axioms sum_edges
end Paper01.GapThresholdHistory
