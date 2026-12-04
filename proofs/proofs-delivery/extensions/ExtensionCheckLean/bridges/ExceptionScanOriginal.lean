import ColumnBatchOriginal
import ExtensionCheck.ExceptionScan
import ExtensionCheck.ExceptionRandomized

/-! The exceptional-column search of Appendix L in the historical address-list
model. Each private shift specifies a rule and a decoder before any cell is seen. -/
namespace Paper01.Graph.ExceptionScanOriginal
open Finset Adaptive HiddenSearch ExceptionUpper ExceptionScan ObservedMatching DegreeException


variable {n h : ℕ} [NeZero h]
set_option linter.unusedSectionVars false

abbrev Board (n : ℕ) := Fin n → Fin n → Bool
abbrev Record (n : ℕ) := Finset (Fin n) × Board n

def masked (S : Finset (Fin n)) (G : Board n) : Board n :=
  fun i j => if j ∈ S then G i j else false

def install (S : Finset (Fin n)) (bits : ↥S → Fin n → Bool) (previous : Board n) : Board n :=
  fun i j => if hj : j ∈ S then bits ⟨j,hj⟩ i else previous i j

theorem real_install (S T : Finset (Fin n)) (G : Board n) :
    install T (fun j i => G i j.val) (masked S G) = masked (S ∪ T) G := by
  funext i j
  by_cases ht : j ∈ T <;> by_cases hs : j ∈ S <;> simp [install, masked, hs, ht]

def groupCols (candidate : Fin h → Fin n) (w : Fin h) (reserve : Finset (Fin n))
    (q : Finset (Fin h)) : Finset (Fin n) :=
  reserve ∪ q.image (fun i => candidate (label w i))

def marked (d : ℕ) (candidate : Fin h → Fin n) (G : Board n) (i : Fin h) : Bool :=
  decide (d+1 ≤ (columnNeighbors G (candidate i)).card)

def Hit (d : ℕ) (candidate : Fin h → Fin n) (w : Fin h) (q : Finset (Fin h))
    (G : Board n) : Prop := ∃ i ∈ q, marked d candidate G (label w i) = true

theorem hit_masked (d : ℕ) (candidate : Fin h → Fin n) (w : Fin h) (q : Finset (Fin h))
    (S reserve : Finset (Fin n)) (G : Board n) :
    Hit d candidate w q (masked (S ∪ groupCols candidate w reserve q) G) ↔
      Hit d candidate w q G := by
  have eqmark (i : Fin h) (hi : i ∈ q) :
      marked d candidate (masked (S ∪ groupCols candidate w reserve q) G) (label w i) =
      marked d candidate G (label w i) := by
    have hm : candidate (label w i) ∈ S ∪ groupCols candidate w reserve q :=
      mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩))
    have he : columnNeighbors (masked (S ∪ groupCols candidate w reserve q) G)
          (candidate (label w i)) = columnNeighbors G (candidate (label w i)) := by
      ext r
      simp [columnNeighbors, masked, hm]
    simp [marked, he]
  constructor <;> rintro ⟨i, hi, he⟩ <;> refine ⟨i, hi, ?_⟩
  · rwa [← eqmark i hi]
  · rwa [eqmark i hi]

noncomputable def program (d : ℕ) (candidate : Fin h → Fin n) (w : Fin h) :
    (reserve old : Finset (Fin n)) → Board n → List (Finset (Fin h)) → ColumnBatchOriginal.Tree n (Record n)
  | _, old, prev, [] => .done (old, prev)
  | reserve, old, prev, q :: qs => by
    classical
    let T := groupCols candidate w reserve q
    exact .group T fun bits =>
      let next := install T bits prev
      if Hit d candidate w q next then .done (old ∪ T, next)
      else program d candidate w ∅ (old ∪ T) next qs

theorem accounting (d : ℕ) (candidate : Fin h → Fin n) (w : Fin h) (G : Board n)
    (qs : List (Finset (Fin h))) (reserve old : Finset (Fin n)) :
    let t := program d candidate w reserve old (masked old G) qs
    let L := submitted candidate (marked d candidate G) w reserve qs
    ColumnBatchOriginal.eval G t = (old ∪ covered L, masked (old ∪ covered L) G) ∧
      ColumnBatchOriginal.batches G t = L.length ∧ ColumnBatchOriginal.cost G t = n * volume L := by
  classical
  induction qs generalizing reserve old with
  | nil => simp [program, submitted, ColumnBatchOriginal.eval, ColumnBatchOriginal.batches, ColumnBatchOriginal.cost, volume, covered]
  | cons q qs ih =>
    let T := groupCols candidate w reserve q
    have hiff := hit_masked d candidate w q old reserve G
    by_cases ht : Hit d candidate w q G
    · have hm := hiff.mpr ht
      have hp : ∃ i ∈ q, marked d candidate G (label w i) = true := ht
      simp only [program, ColumnBatchOriginal.eval, ColumnBatchOriginal.batches, ColumnBatchOriginal.cost,
        submitted, real_install, if_pos hm, if_pos hp, covered, volume, List.length_cons]
      simp [groupCols]
    · have hm := mt hiff.mp ht
      have hp : ¬ ∃ i ∈ q, marked d candidate G (label w i) = true := ht
      obtain ⟨he, hb, hc⟩ := ih ∅ (old ∪ T)
      dsimp only at he hb hc ⊢
      simp only [program, ColumnBatchOriginal.eval, ColumnBatchOriginal.batches, ColumnBatchOriginal.cost, submitted, real_install, if_neg hm,
        if_neg hp, covered, volume, List.length_cons]
      change _ = (old ∪ (T ∪ _), _) ∧ _ = _ ∧ _ = _
      rw [he, hb, hc]
      simp [T, groupCols, union_assoc, Nat.mul_add]

noncomputable def decoder (d : ℕ) (tree : ColumnBatchOriginal.Tree n (Record n))
    (history : Transcript (Fin n × Fin n) Bool) : Option (Witness (Fin n) (Fin n) (d+1)) :=
  (ColumnBatchOriginal.decode tree history).bind fun z => decodeBits z.1 (fun j i => z.2 i j.val) d

/-- The working branch always outputs a maximum matching on the promise.
Uniformly averaging the original recorded costs over its h private tapes
gives the stated finite bound, with at most b address-list batches. -/
theorem original_working_upper {d b : ℕ} (hb : 0 < b) (candidate : Fin h → Fin n)
    (reserve : Finset (Fin n)) (hr : reserve.card = d+1) :
    ∃ (ask : Fin h → Rule (Fin n × Fin n) Bool)
      (out : Fin h → Transcript (Fin n × Fin n) Bool → Option (Witness (Fin n) (Fin n) (d+1))),
    ∀ G : Board n, (∀ c, d ≤ (columnNeighbors G c).card) →
      (∃ t, d+1 ≤ (columnNeighbors G (candidate t)).card) →
      (univ.biUnion (columnNeighbors G)).card ≤ d+1 →
      (∀ w, ∃ x, out w (run (ask w) (ColumnBatchOriginal.oracle G) b) = some x ∧
        Valid (columnNeighbors G) x ∧ ∀ k, HasMatching (columnNeighbors G) k → k ≤ d+1) ∧
      (∑ w : Fin h, ((queryCount (run (ask w) (ColumnBatchOriginal.oracle G) b) : ℕ) : ℝ))/h ≤
        n*((d+1:ℕ) + ((h:ℝ)*(b+1)/(2*b)+1/2)) := by
  obtain ⟨qs, _, hall⟩ := working_upper hb candidate reserve hr
  let tree (w : Fin h) := program d candidate w reserve ∅ (fun _ _ => false) qs
  refine ⟨fun w => ColumnBatchOriginal.ask (tree w), fun w => decoder d (tree w), ?_⟩
  intro G hdeg htarget hactive
  let L (w : Fin h) := submitted candidate (marked d candidate G) w reserve qs
  obtain ⟨hs, havg⟩ := hall G hdeg htarget hactive
  have hz : masked ∅ G = fun _ _ => false := by funext i j; simp [masked]
  have hac (w : Fin h) :
      ColumnBatchOriginal.eval G (tree w) = (covered (L w), masked (covered (L w)) G) ∧
      ColumnBatchOriginal.batches G (tree w) = (L w).length ∧ ColumnBatchOriginal.cost G (tree w) = n * volume (L w) := by
    simpa only [tree, L, hz, empty_union] using accounting d candidate w G qs reserve ∅
  have hcomp (w : Fin h) := ColumnBatchOriginal.compiled G (tree w) b ((hac w).2.1 ▸ (hs w).1)
  constructor
  · intro w
    obtain ⟨_, x, hdec, hvalid, hmax⟩ := hs w
    refine ⟨x, ?_, hvalid, hmax⟩
    change decoder d (tree w) _ = some x
    have he := (hcomp w).1
    simp only [decoder, he, (hac w).1, Option.bind_some]
    change decodeBits (covered (L w)) (fun j i => masked (covered (L w)) G i j.val) d = some x
    have hm : (fun (j : ↥(covered (L w))) i => masked (covered (L w)) G i j.val) =
        (fun j i => G i j.val) := by funext j i; simp [masked, j.property]
    rw [hm]
    exact hdec
  · have costEq (w : Fin h) : queryCount (run (ColumnBatchOriginal.ask (tree w)) (ColumnBatchOriginal.oracle G) b) =
        n * volume (L w) := (hcomp w).2.trans (hac w).2.2
    simp_rw [costEq]
    exact havg

/-- A valid decoded witness together with a bound on every matching. -/
def Succeeds (G : Board n) {d : ℕ} (o : Option (Witness (Fin n) (Fin n) (d+1))) : Prop :=
  ∃ x, o = some x ∧ Valid (columnNeighbors G) x ∧
    ∀ k, HasMatching (columnNeighbors G) k → k ≤ d+1

theorem no_query_cost (G : Board n) (b : ℕ) :
    queryCount (run (fun _ _ => []) (ColumnBatchOriginal.oracle G) b) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [queryCount_succ, List.length_nil, Nat.zero_add, ih]

open ExceptionRandomized
open scoped Classical

/-- Complete p-activation in the original address-list model. Each tape has
exactly b slots (empty after stopping or when inactive); success and cost use
the very same fixed rule and history decoder. -/
theorem randomized_original {d b : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hb : 0 < b)
    (candidate : Fin h → Fin n) (reserve : Finset (Fin n)) (hr : reserve.card = d+1) :
    ∃ (asks : Tape h → Rule (Fin n × Fin n) Bool)
      (outs : Tape h → Transcript (Fin n × Fin n) Bool → Option (Witness (Fin n) (Fin n) (d+1))),
    (∀ t : Tape h, 0 ≤ weight p t) ∧ (∑ t : Tape h, weight p t) = 1 ∧
    ∀ G : Board n, (∀ c, d ≤ (columnNeighbors G c).card) →
      (∃ t, d+1 ≤ (columnNeighbors G (candidate t)).card) →
      (univ.biUnion (columnNeighbors G)).card ≤ d+1 →
      expectation p (fun t => if Succeeds G (outs t (run (asks t) (ColumnBatchOriginal.oracle G) b))
        then 1 else 0) = p ∧
      expectation p (fun t => (queryCount (run (asks t) (ColumnBatchOriginal.oracle G) b) : ℝ)) ≤
        p * (n*((d+1:ℕ) + ((h:ℝ)*(b+1)/(2*b)+1/2))) := by
  classical
  obtain ⟨a, f, hard⟩ := original_working_upper hb candidate reserve hr
  let asks (t : Tape h) : Rule (Fin n × Fin n) Bool := if t.1 then a t.2 else fun _ _ => []
  let outs (t : Tape h) (l : Transcript (Fin n × Fin n) Bool) := if t.1 then f t.2 l else none
  refine ⟨asks, outs, nonnegative hp hp1, normalized p, ?_⟩
  intro G hd hf hac
  obtain ⟨hs, hcost⟩ := hard G hd hf hac
  constructor
  · have bits (t : Tape h) :
        (if Succeeds G (outs t (run (asks t) (ColumnBatchOriginal.oracle G) b))
          then (1:ℝ) else 0) = (if t.1 then 1 else 0) := by
      rcases t with ⟨flag,w⟩
      cases flag
      · simp [asks, outs, Succeeds]
      · simpa [asks, outs] using
          (if_pos (show Succeeds G (f w (run (a w) (ColumnBatchOriginal.oracle G) b)) from hs w) :
            (if Succeeds G (f w (run (a w) (ColumnBatchOriginal.oracle G) b)) then (1:ℝ) else 0) = 1)
    simpa only [bits] using (gated_mass (h:=h) p)
  · have cost (t : Tape h) :
        (queryCount (run (asks t) (ColumnBatchOriginal.oracle G) b) : ℝ) =
          (if t.1 then (queryCount (run (a t.2) (ColumnBatchOriginal.oracle G) b) : ℝ) else 0) := by
      rcases t with ⟨flag,w⟩
      cases flag <;> simp [asks, no_query_cost]
    simp_rw [cost]
    rw [gated_expectation p (fun w => (queryCount (run (a w) (ColumnBatchOriginal.oracle G) b) : ℝ))]
    exact mul_le_mul_of_nonneg_left hcost hp

#print axioms randomized_original
#print axioms original_working_upper
end Paper01.Graph.ExceptionScanOriginal




