import GapMaskLocalValueMain
import GapMaskRandomBoard

/-! Two batches suffice for the exact local value of any rational bounded
board with at most one column differing from the all-ones background.
The first batch is a row, the second is either empty or a column. -/
namespace Paper01.GapMaskRandomTwo
open Adaptive Finset BinaryReduction.FrontTwoBatch FrontHistLocal
open GapMaskProbe GapCutLocal Upper.DenseTransfer FrontBlind GapMaskLocalValueMain
open scoped Classical
noncomputable section
variable {n H : ℕ}

abbrev Replies (n : ℕ) := List (Cell n × ℚ)

def row (r : Fin n) : List (Cell n) := univ.toList.map (fun c => (r,c))
def col (c : Fin n) : List (Cell n) := univ.toList.map (fun r => (r,c))

def read (A : Board n) (cells : List (Cell n)) : Replies n :=
  cells.map fun u => (u,A u)

def lookup (t : Replies n) (u : Cell n) : ℚ :=
  if h : ∃ v, (u,v) ∈ t then h.choose else 1

private theorem seen {u : Cell n} (A : Board n) {cells : List (Cell n)} (hu : u ∈ cells) :
    lookup (read A cells) u = A u := by
  have ex : ∃ v, (u,v) ∈ read A cells := ⟨A u,List.mem_map.mpr ⟨u,hu,rfl⟩⟩
  rw [lookup,dif_pos ex]
  obtain ⟨i,_,eq⟩ := List.mem_map.mp ex.choose_spec
  have iu : i = u := congrArg Prod.fst eq
  subst i
  exact (congrArg Prod.snd eq).symm

private theorem row_seen (r j : Fin n) (A : Board n) :
    lookup (read A (row r)) (r,j) = A (r,j) :=
  seen A (List.mem_map.mpr ⟨j,by simp,rfl⟩)

private theorem col_seen (r j : Fin n) (A : Board n) :
    lookup (read A (col j)) (r,j) = A (r,j) :=
  seen A (List.mem_map.mpr ⟨r,by simp,rfl⟩)

def exception (r : Fin n) (t : Replies n) : Option (Fin n) :=
  if h : ∃ j, lookup t (r,j) ≠ 1 then some h.choose else none

def second (r : Fin n) (t : Replies n) : List (Cell n) :=
  match exception r t with
  | none => []
  | some c => col c

def rule (r : Fin n) : Rule (Cell n) ℚ
  | 0, _ => row r
  | 1, t::_ => second r t
  | _, _ => []

def reconstructed (j : Fin n) (t : Replies n) : Board n :=
  fun a => if a.2 = j then lookup t a else 1

def report (L : Layout n H) (r : Fin n) : Transcript (Cell n) ℚ → ℝ
  | t::s::_ =>
    match exception r s with
    | none => 1
    | some j => value L (reconstructed j t)
  | _ => 0

def Actual (A : Board n) (r : Fin n) : Transcript (Cell n) ℚ :=
  run (rule r) (fun _ => A) 2

theorem record (A : Board n) (r : Fin n) :
    Actual A r = [read A (second r (read A (row r))), read A (row r)] := rfl

theorem queries (r : Fin n) (A : Board n) : ((Actual A r).map List.length).sum ≤ 2*n := by
  rw [record]
  have two (s : Replies n) : (second r s).length ≤ n := by
    cases h : exception r s <;> simp [second,h,col]
  have size := two (read A (row r))
  change (read A (second r (read A (row r)))).length + ((read A (row r)).length+0) ≤ 2*n
  have rd (s : List (Cell n)) : (read A s).length = s.length := List.length_map ..
  have rs : (row r).length = n := by simp [row]
  rw [Nat.add_zero,rd,rd,rs]
  omega

private theorem one_value (L : Layout n H) {r : Fin n} (hr : r ∈ L.P 0) (A : Board n)
    (bounded : ∀ a, A a ≤ 1) (ones : ∀ j, A (r,j) = 1) : value L A = 1 := by
  let o := solve (mat A) L.P L.Q L.b L.monP L.monQ L.rowNonempty L.colNonempty
    (fun k => L.betaNonneg.trans (L.betaLeast k))
  have pure := blend_mem L.monP hr r (t:=0) (by norm_num) (by norm_num)
    (fun k => L.betaNonneg.trans (L.betaLeast k))
  have rowLo := o.rowUpper _ pure
  have pe : pay (mat A) (blend r r 0) o.y = 1 := by
    have eq : blend r r 0 = atom r 1 := by funext a; simp [blend,atom]
    rw [eq]
    simp [pay,dot,atom,ite_mul,mat,ones,o.hy.1.2]
  have bd (i j : Fin n) : mat A i j ≤ 1 := by unfold mat; exact_mod_cast bounded (i,j)
  have sup : pay (mat A) o.x o.y ≤ 1 := by
    have step (i : Fin n) : dot o.y (mat A i) ≤ 1 := by
      apply (dot_mono o.hy.1.1 (bd i)).trans
      simp [dot,o.hy.1.2]
    apply (dot_mono o.hx.1.1 step).trans
    simp [dot,o.hx.1.2]
  exact le_antisymm ((o.colLower _ o.hy).trans sup) (pe.symm.trans_le rowLo)

/-- The rule receives the sampled row but has no knowledge of the
exceptional column or of any of its entries before querying. -/
theorem exact_two (L : Layout n H) {r : Fin n} (hr : r ∈ L.P 0) (A : Board n)
    (bounded : ∀ a, A a ≤ 1) (promise : ∃ j, ∀ a : Cell n, a.2 ≠ j → A a = 1) :
    report L r (Actual A r) = value L A ∧ ((Actual A r).map List.length).sum ≤ 2*n := by
  refine ⟨?_,queries _ _⟩
  rw [record]
  obtain ⟨j,hj⟩ := promise
  by_cases h : ∃ c, lookup (read A (row r)) (r,c) ≠ 1
  · have cj : h.choose = j := by
      by_contra ne
      exact h.choose_spec ((row_seen r h.choose A).trans (hj _ ne))
    have ex : exception r (read A (row r)) = some j := by
      simp [exception,h,cj]
    have eq : reconstructed j (read A (col j)) = A := by
      funext a
      obtain ⟨i,c⟩ := a
      by_cases hc : c = j
      · subst c
        simpa [reconstructed] using col_seen i j A
      · simp [reconstructed,hc,hj (i,c) hc]
    simp [report,second,ex,eq]
  · have ex : exception r (read A (row r)) = none := by simp [exception,h]
    have all (c : Fin n) : A (r,c) = 1 := by
      by_contra n
      exact h ⟨c,fun eq => n ((row_seen r c A).symm.trans eq)⟩
    simp [report,ex,one_value L hr A bounded all]

#print axioms queries
#print axioms exact_two
end
end Paper01.GapMaskRandomTwo
