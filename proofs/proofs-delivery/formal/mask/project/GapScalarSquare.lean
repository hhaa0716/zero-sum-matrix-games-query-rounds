import GapScalarBoard
import FrontHistLocal

/-! Square binary embedding for the one-batch fixed-candidate scalar-gap test.
    Exactly the nFar by 2m private cells are supplied by the statistical board. -/
namespace Paper01.GapScalarSquare
open Finset GapCutLocal FrontBlind Upper.DenseTransfer
open BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {N m : ℕ} {r : ℝ}

abbrev rowsize (N m : ℕ) := N+2*m+2
abbrev Label (N m : ℕ) := Fin (rowsize N m)
abbrev Asset (N m : ℕ) := Fin N × Fin (2*m)
abbrev Bits (N m : ℕ) := Asset N m → Bool
abbrev Group (N m : ℕ) := (Fin N ⊕ Fin (2*m)) ⊕ Fin 2

def code (N m : ℕ) : Group N m ≃ Label N m :=
  ((finSumFinEquiv : (Fin N ⊕ Fin (2*m)) ≃ Fin (N+2*m)).sumCongr
    (Equiv.refl (Fin 2))).trans finSumFinEquiv

def halves (m : ℕ) : (Fin m ⊕ Fin m) ≃ Fin (2*m) :=
  finSumFinEquiv.trans (finCongr (by omega))

def farTag : Group N m → Option (Fin N)
  | .inl (.inl i) => some i
  | _ => none

def colTag : Group N m → Option (Fin (2*m))
  | .inl (.inr j) => some j
  | _ => none

def rowAddr (a : Cell (rowsize N m)) : Option (Asset N m) := do
  let i ← farTag ((code N m).symm a.1)
  let j ← colTag ((code N m).symm a.2)
  return (i,j)

def rawBit (w : Bits N m) (i j : Label N m) : Bool :=
  match rowAddr (i,j) with
  | some a => w a
  | none => false

def core (N m : ℕ) : Set (Label N m) :=
  {i | farTag ((code N m).symm i) = none}

def tagBit {m : ℕ} (j : Fin (2*m)) : Bool := ((halves m).symm j).isLeft

def flag (j : Label N m) : Bool :=
  (colTag ((code N m).symm j)).elim false tagBit

def left (N m : ℕ) : Label N m := code N m (.inr 0)
def right (N m : ℕ) : Label N m := code N m (.inr 1)

def table (w : Bits N m) (a : Cell (rowsize N m)) : ℚ :=
  if a.1 ∈ core N m then
    (if flag a.2 = decide (a.1 ≠ right N m) then 1 else 0)
  else if rawBit w a.1 a.2 then 1 else 0

theorem depends (u v : Bits N m) (j : Cell (rowsize N m))
    (h : ∀ a, rowAddr j = some a → u a = v a) : table u j = table v j := by
  have same : rawBit u j.1 j.2 = rawBit v j.1 j.2 := by
    unfold rawBit
    cases ep : rowAddr (j.1,j.2) with
    | none => rfl
    | some a => exact h a ep
  simp only [table,same]

theorem core_public (u v : Bits N m) (j : Cell (rowsize N m))
    (hr : j.1 ∈ core N m) : table u j = table v j := by
  simp only [table,if_pos hr]

theorem binary (w : Bits N m) (a : Cell (rowsize N m)) :
    table w a = 0 ∨ table w a = 1 := by
  unfold table
  split <;> split <;> simp

theorem realize (w : Bits N m) (i j : Label N m) :
    (table w (i,j):ℝ) = GapScalarBoard.board (core N m) (right N m) flag (rawBit w) i j := by
  unfold table GapScalarBoard.board
  by_cases hi : i ∈ core N m
  · simp only [if_pos hi]
    by_cases hb : i = right N m <;> cases h : flag j <;> simp_all
  · simp only [if_neg hi]
    cases h : rawBit w i j <;> norm_num

def q (N m : ℕ) (j : Label N m) : ℝ :=
  if (colTag ((code N m).symm j)).isSome then 1/(2*(m:ℝ)) else 0

def P (N m : ℕ) : Fin 1 → Set (Label N m) := fun _ => core N m
def Q (N m : ℕ) : Fin 1 → Set (Label N m) := fun _ =>
  {j | (colTag ((code N m).symm j)).isSome}
def caps (r : ℝ) : Fin 1 → ℝ := fun _ => r
def p (N m : ℕ) : Label N m → ℝ := GapMaskProbe.blend (left N m) (right N m) (1/2)

private theorem tagged_sum (f : Label N m → ℝ) :
    (∑ j, f j) = (∑ i : Fin N, f (code N m (.inl (.inl i)))) +
      (∑ j : Fin (2*m), f (code N m (.inl (.inr j)))) +
      ∑ a : Fin 2, f (code N m (.inr a)) := by
  rw [← (code N m).sum_comp f,Fintype.sum_sum_type,Fintype.sum_sum_type]

private theorem q_local (hm : 0<m) (hr : 0≤r) : q N m ∈ poly (Q N m) (caps r) := by
  refine ⟨⟨fun j => ?_,?_⟩,fun k => ?_⟩
  · unfold q; split <;> positivity
  · rw [tagged_sum]
    simp [q,colTag]
    field_simp
  · have z : FrontCover.outside (q N m) (Q N m k) = 0 := by
      apply sum_eq_zero
      intro j hj
      have no := (mem_filter.mp hj).2
      change ¬(colTag ((code N m).symm j)).isSome at no
      simp [q,no]
    exact z.le.trans hr

private theorem balanced (N : ℕ) (hm : 0<m) :
    dot (q N m) (fun j => if flag j then 1 else 0) = 1/2 := by
  rw [dot,tagged_sum]
  simp only [flag,q,Equiv.symm_apply_apply,colTag,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,zero_mul,sum_const_zero,Option.isSome_some,Option.elim_some,
    zero_add,add_zero]
  rw [← (halves m).sum_comp (fun j => 1/(2*(m:ℝ)) * (if tagBit j then 1 else 0)),
    Fintype.sum_sum_type]
  simp [tagBit]
  field_simp

def bitMean (w : Bits N m) (i : Fin N) : ℝ :=
  (∑ j, if w (i,j) then (1:ℝ) else 0)/(2*m:ℕ)

def auc (w : Bits N m) (i j : Label N m) : ℝ := table w (i,j)

private theorem far_mean (w : Bits N m) (i : Fin N) :
    dot (q N m) (auc w (code N m (.inl (.inl i)))) = bitMean w i := by
  rw [dot,tagged_sum]
  simp [q,auc,table,core,farTag,colTag,rawBit,rowAddr,bitMean,div_eq_mul_inv,
    ← Finset.mul_sum,mul_comm]
  left
  simp [apply_ite]

def actualGap (w : Bits N m) (r : ℝ) : ℝ :=
  sSup (GapScalarBoard.gaps (auc w) (P N m) (Q N m) (caps r) (p N m) (q N m))

theorem exact (hm : 0<m) (w : Bits N m) (h0 : 0≤r) (h1 : r≤1) :
    ∃ i : Label N m,
      (∀ j, dot (q N m) (auc w j) ≤ dot (q N m) (auc w i)) ∧
      actualGap w r = r*(dot (q N m) (auc w i)-1/2) := by
  have : Nonempty (Label N m) := ⟨left N m⟩
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => dot (q N m) (auc w j)) univ_nonempty
  have hA : auc w = GapScalarBoard.board (core N m) (right N m) flag (rawBit w) :=
    funext (fun a => funext (realize w a))
  have peak j := hi j (mem_univ _)
  refine ⟨i,peak,?_⟩
  have mon : Monotone (P N m) := fun _ _ _ => Set.Subset.rfl
  have hleft : left N m ∈ P N m 0 := by simp [P,core,left,farTag]
  have hright : right N m ∈ P N m 0 := by simp [P,core,right,farTag]
  have ne : left N m ≠ right N m := by simp [left,right]
  have orig := GapScalarBoard.exact mon hleft hright ne (c:=caps r) h0 h1
    (fun _ => le_rfl) (rawBit w) (q_local hm h0) (balanced N hm) i
    (by simpa only [P,hA] using peak)
  change sSup _ = _
  rw [hA]
  exact orig.2.csSup_eq

theorem low_bound (hm : 0<m) (w : Bits N m) (h0 : 0≤r) (h1 : r≤1)
    {t : ℝ} (ht : 1/2≤t) (lo : ∀ j, bitMean w j ≤ t) :
    actualGap w r ≤ r*(t-1/2) := by
  obtain ⟨i,_,eq⟩ := exact hm w h0 h1
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ h0
  apply sub_le_sub_right
  obtain ⟨g,rfl⟩ := (code N m).surjective i
  rcases g with (j|k)|a
  · exact (far_mean w j).le.trans (lo j)
  all_goals
    apply le_trans _ ht
    have hA : auc w = GapScalarBoard.board (core N m) (right N m) flag (rawBit w) :=
      funext (fun u => funext (realize w u))
    rw [hA]
    exact (GapScalarBoard.core_mean (by simp [core,farTag]) (q_local (N:=N) hm h0).1 (balanced N hm)).le

theorem high_bound (hm : 0<m) (w : Bits N m) (h0 : 0≤r) (h1 : r≤1) (j : Fin N) :
    r*(bitMean w j-1/2) ≤ actualGap w r := by
  obtain ⟨i,peak,eq⟩ := exact hm w h0 h1
  rw [eq,← far_mean w j]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (peak _) _) h0

theorem candidate (N : ℕ) (hm : 0<m) (hr : 0≤r) :
    p N m ∈ poly (P N m) (caps r) ∧ q N m ∈ poly (Q N m) (caps r) := by
  refine ⟨?_,q_local hm hr⟩
  refine ⟨⟨fun i => ?_,?_⟩,fun k => ?_⟩
  · unfold p GapMaskProbe.blend GapMaskProbe.atom
    split <;> split <;> norm_num
  · norm_num [p,GapMaskProbe.blend,GapMaskProbe.atom,sum_add_distrib]
  · have h1 : left N m ∈ P N m k := by simp [P,core,left,farTag]
    have h2 : right N m ∈ P N m k := by simp [P,core,right,farTag]
    simpa [FrontCover.outside,p,GapMaskProbe.blend,GapMaskProbe.atom,sum_add_distrib,h1,h2,caps]
      using hr

#print axioms depends
#print axioms core_public
#print axioms candidate
#print axioms binary
#print axioms exact
#print axioms low_bound
#print axioms high_bound
end
end Paper01.GapScalarSquare
