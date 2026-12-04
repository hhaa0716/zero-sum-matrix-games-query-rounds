import TightMWBasic
import ZeroErrorSampling
import Mathlib.Tactic

/-! Readout from the two gain vectors. Every single readout uses the counts of
the paid rows/columns only. The proof applies weak duality to both empirical
actions, even when their samples are dependent. -/
namespace Paper01.TightMWReadout
open Finset TightMW
open Paper01.Upper.IntervalSolver Paper01.Upper.ZeroError
open scoped BigOperators
noncomputable section

variable {n : ℕ}
abbrev Trace (n : ℕ) := List (Fin n × Fin n)
abbrev BitBoard (n : ℕ) := Fin n → Fin n → Bool

def board (A : BitBoard n) (i j : Fin n) : ℝ := if A i j then 1 else 0
def rowMax (A : BitBoard n) (h : Trace n) := univ.sup (rowScore A h)
def colMax (A : BitBoard n) (h : Trace n) := univ.sup (colScore A h)
def midpoint (T H K : ℕ) : ℝ := ((T:ℝ) - K + H)/(2*T)

def rowMix (h : Trace n) (ht : 0 < h.length) : Mix (Fin n) :=
  empiricalMix ht (fun k => (h.get k).1)
def colMix (h : Trace n) (ht : 0 < h.length) : Mix (Fin n) :=
  empiricalMix ht (fun k => (h.get k).2)

private theorem map_sum {α : Type*} (h : List α) (a : α → Bool) :
    (h.map (fun p => if a p then (1:ℝ) else 0)).sum = h.countP a := by
  induction h with
  | nil => simp
  | cons p h ih =>
    cases hb : a p <;> simp [ih, hb, add_comm]

private theorem score_sum {α : Type*} (h : List α) (a : α → Bool) :
    (∑ k : Fin h.length, if a (h.get k) then (1:ℝ) else 0) = h.countP a := by
  rw [← List.sum_ofFn]
  change (List.ofFn (fun k : Fin h.length => (fun z => if a z then (1:ℝ) else 0) h[k.val])).sum = _
  exact (congrArg List.sum (List.ofFn_getElem_eq_map h (fun z => if a z then (1:ℝ) else 0))).trans (map_sum h a)

private theorem complementary {α : Type*} (h : List α) (a : α → Bool) :
    h.countP a + h.countP (fun p => !(a p)) = h.length := by
  induction h with
  | nil => simp
  | cons p h ih =>
    cases hb : a p <;> simp [hb] <;> omega

/-- The empirical row/column distributions yield valid security levels given
by the two maxima, before any concentration or potential estimate. -/
theorem interval (A : BitBoard n) (h : Trace n) (ht : 0 < h.length) :
    lower (board A) (rowMix h ht) (((h.length:ℝ)-colMax A h)/h.length) ∧
    upper (board A) (colMix h ht) ((rowMax A h:ℝ)/h.length) := by
  have hp : (0:ℝ) < h.length := by exact_mod_cast ht
  constructor
  · intro j
    rw [rowMix, empirical_mean, SamplingNet.empirical]
    apply (div_le_div_iff_of_pos_right hp).2
    change _ ≤ ∑ k : Fin h.length, if A (h.get k).1 j then (1:ℝ) else 0
    rw [score_sum h (fun p => A p.1 j)]
    have hsum := complementary h (fun p => A p.1 j)
    have hmax : colScore A h j ≤ colMax A h := le_sup (mem_univ j)
    unfold colScore at hmax
    exact_mod_cast (show (h.length:ℤ) - (colMax A h:ℤ) ≤ (h.countP (fun p => A p.1 j):ℤ) by omega)
  · intro i
    rw [colMix, empirical_mean, SamplingNet.empirical]
    apply (div_le_div_iff_of_pos_right hp).2
    change (∑ k : Fin h.length, if A i (h.get k).2 then (1:ℝ) else 0) ≤ _
    rw [score_sum h (fun p => A i p.2)]
    exact_mod_cast (show rowScore A h i ≤ rowMax A h from le_sup (mem_univ i))

/-- Scalar gain control implies both end-user accuracy guarantees. -/
theorem gap_value_correct [NeZero n] (A : BitBoard n) (h : Trace n) (ht : 0 < h.length)
    (s : ℝ) (hs : (rowMax A h:ℝ) + (colMax A h:ℝ) ≤ (1+s)*h.length) :
    fullGap (board A) (rowMix h ht) (colMix h ht) ≤ s ∧
    |midpoint h.length (rowMax A h) (colMax A h) - gameValue (board A)| ≤ s/2 := by
  let b : State (Fin n) (Fin n) :=
    ⟨((h.length:ℝ)-colMax A h)/h.length,(rowMax A h:ℝ)/h.length,rowMix h ht,colMix h ht⟩
  have hb : sound (board A) b := interval A h ht
  have hp : (0:ℝ) < h.length := by exact_mod_cast ht
  have hw : width b ≤ s := by
    change (rowMax A h:ℝ)/h.length - ((h.length:ℝ)-colMax A h)/h.length ≤ s
    rw [← sub_div, div_le_iff₀ hp]
    linarith only [hs]
  obtain ⟨gap,value⟩ := output_guarantee hb hw
  refine ⟨gap,?_⟩
  have heq : midpoint h.length (rowMax A h) (colMax A h) = Upper.IntervalSolver.midpoint b := by
    dsimp [midpoint, Upper.IntervalSolver.midpoint, b]
    ring
  rwa [heq]

theorem value_correct [NeZero n] (A : BitBoard n) (h : Trace n) (ht : 0 < h.length)
    (s : ℝ) (hs : (rowMax A h:ℝ) + (colMax A h:ℝ) ≤ (1+s)*h.length) :
    |midpoint h.length (rowMax A h) (colMax A h) - gameValue (board A)| ≤ s/2 :=
  (gap_value_correct A h ht s hs).2

theorem potential_lower [NeZero n] (A : BitBoard n) (h : Trace n) (η : ℝ) (hη : 0 ≤ η) :
    (1+η)^(rowMax A h + colMax A h) ≤
    (∑ i, (1+η)^rowScore A h i) * (∑ j, (1+η)^colScore A h j) := by
  have one_side (f : Fin n → ℕ) : (1+η)^(univ.sup f) ≤ ∑ i, (1+η)^f i := by
    obtain ⟨i,hi,heq⟩ := exists_mem_eq_sup (univ : Finset (Fin n)) univ_nonempty f
    rw [heq]
    exact single_le_sum (f := fun i => (1+η)^f i) (fun _ _ => by positivity) hi
  rw [pow_add]
  exact mul_le_mul (one_side _) (one_side _) (by positivity) (sum_nonneg fun _ _ => by positivity)

#print axioms gap_value_correct
#print axioms value_correct
#print axioms potential_lower
end
end Paper01.TightMWReadout
