import Edge2Tree
import FirstReadNormalForm

/-! Exact compilation of the private-tape adaptive transcript after fixing
the tape. A board address represents any number of copies or complements. -/
namespace Edge2
open Paper01.Adaptive Paper01.FirstReadNormalForm
noncomputable section
variable {m n : ℕ} {C : Type} [DecidableEq C]
    (read : C → Fin m × Fin n) (decode : C → Bool → ℚ)

def oracle (B : Board m n) (c : C) : ℚ :=
  decode c (B (read c).1 (read c).2)
def response (B : Board m n) (l : List C) :=
  l.map fun c => (c,oracle read decode B c)

def batch : List C → (List (C × ℚ) → Tree m n) → Tree m n
  | [],k => k []
  | c :: l,k => .ask (read c).1 (read c).2
      (fun b => batch l (fun xs => k ((c,decode c b)::xs)))

def compile (ask : Rule C ℚ) : ℕ → (Transcript C ℚ → Tree m n) → Tree m n
  | 0,k => k []
  | r+1,k => compile ask r (fun tr =>
      batch read decode (ask r tr) (fun xs => k (xs::tr)))

omit [DecidableEq C] in
theorem batchOut (B : Board m n) (l : List C) (k : List (C × ℚ) → Tree m n) :
    answer B (batch read decode l k) =
      answer B (k (response read decode B l)) := by
  induction l generalizing k with
  | nil => rfl
  | cons c l ih => rw [batch,answer,ih];rfl

theorem batchCells (B : Board m n) (l : List C) (k : List (C × ℚ) → Tree m n) :
    cells B (batch read decode l k) =
      l.toFinset.image read ∪ cells B (k (response read decode B l)) := by
  induction l generalizing k with
  | nil => simp [batch,response]
  | cons c l ih =>
    rw [batch,cells,ih,List.toFinset_cons,Finset.image_insert,Finset.insert_union]
    rfl

omit [DecidableEq C] in
theorem compileOut (B : Board m n) (ask : Rule C ℚ) (r : ℕ)
    (k : Transcript C ℚ → Tree m n) :
    answer B (compile read decode ask r k) =
      answer B (k (run ask (fun _ => oracle read decode B) r)) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => rw [compile,ih,batchOut];rfl

theorem compileCells (B : Board m n) (ask : Rule C ℚ) (r : ℕ)
    (k : Transcript C ℚ → Tree m n) :
    let tr := run ask (fun _ => oracle read decode B) r
    cells B (compile read decode ask r k) = (addresses tr).image read ∪ cells B (k tr) := by
  induction r generalizing k with
  | zero => simp [compile,run,addresses]
  | succ r ih =>
    dsimp only
    rw [compile,ih]
    rw [batchCells]
    simp [run,addresses,response,Function.comp_def,Finset.image_union,Finset.union_assoc]

theorem transcriptTree (ask : Rule C ℚ) (r : ℕ) (out : Transcript C ℚ → Vec n) :
    ∃ t : Tree m n, ∀ B : Board m n,
      let tr := run ask (fun _ => oracle read decode B) r
      answer B t = out tr ∧ (cells B t).card ≤ (addresses tr).card := by
  refine ⟨compile read decode ask r (fun tr => .done (out tr)),?_⟩
  intro B tr
  constructor
  · rw [compileOut]; rfl
  · rw [compileCells]
    simp only [cells,Finset.union_empty]
    exact Finset.card_image_le

#print axioms transcriptTree
end
end Edge2
