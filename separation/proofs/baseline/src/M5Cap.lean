import Q5Plan
import S3End

namespace Review.Plan
open Thin Finset Batch2 Paper01.PathCollision
open BinaryReduction.FrontTwoBatch (Board)
open scoped Classical
noncomputable section
variable {n J M : ℕ} {X : Type} (c : Plan n J M X) (Q : ℝ)

def plan (A : Board n) (t : ℕ) : List (Cell n) :=
  if (paid c.ask (grid J A) (t+1):ℝ) ≤ Q then (c.ask (grid J A) t).toList else []

def answer (A : Board n) : X :=
  if (paid c.ask (grid J A) M:ℝ) ≤ Q then c.out (grid J A)
  else c.out (grid J (fun _ => 0))

theorem stop (A B : Board n) (t : ℕ) (le : t ≤ M)
    (h : Paper01.Upper.CausalCompiler.agree (c.plan Q) A B t) :
    let a := grid J A
    let b := grid J B
    (paid c.ask a t = paid c.ask b t ∧ Thin.agree c.ask a b t) ∨
      (Q < (paid c.ask a t:ℝ) ∧ Q < (paid c.ask b t:ℝ)) := by
  let a := grid J A
  let b := grid J B
  induction t with
  | zero => exact Or.inl ⟨rfl,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ t ih =>
    obtain ⟨eq,past⟩|⟨overA,overB⟩ :=
      ih (Nat.le_of_succ_le le) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    · have next := c.step t le a b past
      have same : paid c.ask a (t+1) = paid c.ask b (t+1) := by
        rw [paid_next,paid_next,eq,next]
      by_cases ok : (paid c.ask a (t+1):ℝ) ≤ Q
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
    · have next := c.step t ht _ _ past
      unfold plan
      rw [paid_next,paid_next,eq,next]
    · have la : Q < (paid c.ask (grid J A) (t+1):ℝ) :=
        oa.trans_le (Nat.cast_le.mpr (by rw [paid_next];omega))
      have lb : Q < (paid c.ask (grid J B) (t+1):ℝ) :=
        ob.trans_le (Nat.cast_le.mpr (by rw [paid_next];omega))
      unfold plan;rw [if_neg la.not_ge,if_neg lb.not_ge]
  · intro A B _ _ h
    obtain ⟨eq,past⟩|⟨oa,ob⟩ := c.stop Q A B M le_rfl h
    · unfold answer;rw [eq,c.obs _ _ past]
    · unfold answer;rw [if_neg oa.not_ge,if_neg ob.not_ge]

theorem cap (hQ : 0 ≤ Q) (A : Board n) (t : ℕ) :
    (↑(∑ j ∈ range t, (c.plan Q A j).length):ℝ) ≤ Q ∧
    (∑ j ∈ range t, (c.plan Q A j).length) ≤ paid c.ask (grid J A) t := by
  induction t with
  | zero => simp [paid,hQ]
  | succ t ih =>
    rw [sum_range_succ]
    by_cases ok : (paid c.ask (grid J A) (t+1):ℝ) ≤ Q
    · have cnt : (c.plan Q A t).length = (c.ask (grid J A) t).card := by
        unfold plan;rw [if_pos ok,length_toList]
      have e : (∑ j ∈ range t, (c.plan Q A j).length) + (c.plan Q A t).length ≤
          paid c.ask (grid J A) (t+1) := by
        rw [cnt,paid_next]
        exact Nat.add_le_add_right ih.2 _
      exact ⟨(Nat.cast_le.mpr e).trans ok,e⟩
    · have empty : c.plan Q A t = [] := if_neg ok
      rw [empty,List.length_nil,add_zero,paid_next]
      exact ⟨ih.1,ih.2.trans (Nat.le_add_right _ _)⟩

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open BinaryReduction.WholeWindow MeasureTheory Bandit Batch2 Complexity

def query (Q : ℝ) : Rule (Cell n) ℚ :=
  queryRule (fun _ => True) (cached (c.plan Q))

def read (Q : ℝ) (tr : Transcript (Cell n) ℚ) : X :=
  readOutput (c.answer Q (fun _ => 0)) (fun _ => True) (cached (c.plan Q)) (c.answer Q) M tr


theorem hard (hQ : 0 < Q) (A : Raw n) :
    let tr := run (c.query Q) (fun _ => A) M
    (addresses tr).card = queryCount tr ∧ (queryCount tr:ℝ) ≤ Q ∧
      c.read Q tr = c.answer Q A := by
  have ca := c.causal Q
  have cc := cached_causal ca
  refine ⟨Unified.distinct ca A trivial,?_,compiled_output cc A trivial _⟩
  unfold query
  rw [compiled_cost cc A trivial]
  exact (Nat.cast_le.mpr (Finset.sum_le_sum (fun j _ =>
    cached_batch_le (c.plan Q) A j))).trans (c.cap Q hQ.le A M).1


#print axioms hard
end
end Review.Plan
