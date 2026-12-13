import S3Script

/-! Charge the complete next batch before it is read. Once the total
planned cost exceeds Q all remaining asks are empty. -/
namespace Thin.Script
open Finset Batch2 BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J M : ℕ} (c : Script n J M) (Q : ℝ)

def plan (A : Board n) (t : ℕ) : List (Cell n) :=
  if (paid c.requests (grid J A) (t+1):ℝ) ≤ Q then (c.requests (grid J A) t).toList else []

def answer (A : Board n) : Answer n :=
  if (paid c.requests (grid J A) M:ℝ) ≤ Q then c.response (grid J A)
  else c.response (grid J (fun _ => 0))

theorem stop (A B : Board n) (t : ℕ) (le : t ≤ M)
    (h : Paper01.Upper.CausalCompiler.agree (c.plan Q) A B t) :
    let a := grid J A
    let b := grid J B
    (paid c.requests a t = paid c.requests b t ∧ Thin.agree c.requests a b t) ∨
      (Q < (paid c.requests a t:ℝ) ∧ Q < (paid c.requests b t:ℝ)) := by
  let a := grid J A
  let b := grid J B
  induction t with
  | zero => exact Or.inl ⟨rfl,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ t ih =>
    obtain ⟨eq,past⟩|⟨overA,overB⟩ :=
      ih (Nat.le_of_succ_le le) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    · have next := c.next t le a b past
      have same : paid c.requests a (t+1) = paid c.requests b (t+1) := by
        rw [paid_next,paid_next,eq,next]
      by_cases ok : (paid c.requests a (t+1):ℝ) ≤ Q
      · refine Or.inl ⟨same,?_⟩
        intro j hj i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with old|he
        · exact past _ old _ hi
        subst j
        have seen : i ∈ c.plan Q A t := by
          unfold plan
          rw [if_pos ok,mem_toList]
          exact hi
        have e := h _ (Nat.lt_succ_self _) _ seen
        simp only [board,grid,e]
      · have large := lt_of_not_ge ok
        exact Or.inr ⟨large,by rw [← same];exact large⟩
    · right
      exact ⟨lt_of_lt_of_le overA (Nat.cast_le.mpr (by rw [paid_next];omega)),
        lt_of_lt_of_le overB (Nat.cast_le.mpr (by rw [paid_next];omega))⟩

theorem causal :
    Paper01.Upper.CausalCompiler.Causal (fun _ => True) (c.plan Q) (c.answer Q) M := by
  constructor
  · intro A B _ _ t ht h
    obtain ⟨eq,past⟩|⟨oa,ob⟩ := c.stop Q A B t ht.le h
    · have next := c.next t ht _ _ past
      unfold plan
      rw [paid_next,paid_next,eq,next]
    · have la : Q < (paid c.requests (grid J A) (t+1):ℝ) :=
        oa.trans_le (Nat.cast_le.mpr (by rw [paid_next];omega))
      have lb : Q < (paid c.requests (grid J B) (t+1):ℝ) :=
        ob.trans_le (Nat.cast_le.mpr (by rw [paid_next];omega))
      unfold plan;rw [if_neg la.not_ge,if_neg lb.not_ge]
  · intro A B _ _ h
    obtain ⟨eq,past⟩|⟨oa,ob⟩ := c.stop Q A B M le_rfl h
    · unfold answer;rw [eq,c.last _ _ past]
    · unfold answer;rw [if_neg oa.not_ge,if_neg ob.not_ge]

theorem cap (hQ : 0 ≤ Q) (A : Board n) (t : ℕ) :
    (↑(∑ j ∈ range t, (c.plan Q A j).length):ℝ) ≤ Q ∧
    (∑ j ∈ range t, (c.plan Q A j).length) ≤ paid c.requests (grid J A) t := by
  induction t with
  | zero => simp [paid,hQ]
  | succ t ih =>
    rw [sum_range_succ]
    by_cases ok : (paid c.requests (grid J A) (t+1):ℝ) ≤ Q
    · have cnt : (c.plan Q A t).length = (c.requests (grid J A) t).card := by
        unfold plan;rw [if_pos ok,length_toList]
      have e : (∑ j ∈ range t, (c.plan Q A j).length) + (c.plan Q A t).length ≤
          paid c.requests (grid J A) (t+1) := by
        rw [cnt,paid_next]
        exact Nat.add_le_add_right ih.2 _
      exact ⟨(Nat.cast_le.mpr e).trans ok,e⟩
    · have empty : c.plan Q A t = [] := if_neg ok
      rw [empty,List.length_nil,add_zero,paid_next]
      exact ⟨ih.1,ih.2.trans (Nat.le_add_right _ _)⟩

#print axioms stop
#print axioms causal
#print axioms cap
end
end Thin.Script
