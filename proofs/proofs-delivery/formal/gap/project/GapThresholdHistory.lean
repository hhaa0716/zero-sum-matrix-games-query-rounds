import GapThresholdIndex
import GapExecCenterTree
import GapExecTree
import GapThresholdCoverTree

/-! The terminal empirical history keeps exactly the centers and strategies
used at the corresponding edge of the private random tree. -/
noncomputable section
namespace Paper01.GapThresholdHistory
open GapExecProtocol FrontHistory FrontHistLocal GapExecCenter BinaryReduction.FrontTwoBatch
open Upper.IntervalSolver Upper.ZeroError
variable {n d l k : ℕ} [NeZero n]
local notation "Rec" => Record n d l k

private theorem extendPrefix (hk : 0<k) (A : Board n) (r : List Rec) (a : Rec) :
    Prefix r.length (GapExecTree.restore hk A r) (GapExecTree.restore hk A (a::r)) :=
  put_prefix r.length (GapExecTree.restore hk A r)
    (empiricalMix hk a.2.1) (empiricalMix hk a.2.2)
    (rowScores (⟨a.2.1,a.2.2⟩ : Emp n k) A) (colScores (⟨a.2.1,a.2.2⟩ : Emp n k) A)

theorem all_edges {β : Type*} {C : List β → β → Prop} (h : List β)
    (good : GapThresholdCoverTree.allGood C h) (t : Fin h.length) :
    C (edgeAt h t).1 (edgeAt h t).2 := by
  induction h with
  | nil => exact Fin.elim0 t
  | cons a r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) t
    · simpa using good.2
    · simpa using ih good.1 j

omit [NeZero n] in
private theorem prefix_weaken {i j : ℕ} {h h' : Hist n} (hp : Prefix j h h') (ij : i ≤ j) :
    Prefix i h h' := fun t ht => hp t (lt_of_lt_of_le ht ij)

omit [NeZero n] in
private theorem prefix_trans {j : ℕ} {h h' h'' : Hist n}
    (hp : Prefix j h h') (hq : Prefix j h' h'') : Prefix j h h'' := by
  intro i hi
  obtain ⟨x,y,r,c⟩ := hp i hi
  obtain ⟨x',y',r',c'⟩ := hq i hi
  exact ⟨x.trans x',y.trans y',r.trans r',c.trans c'⟩

theorem post_prefix (hk : 0<k) (A : Board n) (leaf : List Rec) (t : Fin leaf.length) :
    Prefix (t.val+1) (GapExecTree.restore hk A ((edgeAt leaf t).2::(edgeAt leaf t).1))
      (GapExecTree.restore hk A leaf) := by
  induction leaf with
  | nil => exact Fin.elim0 t
  | cons a r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) t
    · simp only [edge_last]; exact fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
    · simp only [edge_prev,Fin.val_castSucc]
      exact prefix_trans (ih j) (prefix_weaken (extendPrefix hk A r a) j.isLt)

theorem pre_prefix (hk : 0<k) (A : Board n) (leaf : List Rec) (t : Fin leaf.length) :
    Prefix t.val (GapExecTree.restore hk A (edgeAt leaf t).1) (GapExecTree.restore hk A leaf) := by
  have hp := extendPrefix hk A (edgeAt leaf t).1 (edgeAt leaf t).2
  rw [edge_len] at hp
  exact prefix_trans hp (prefix_weaken (post_prefix hk A leaf t) (Nat.le_succ _))

theorem centers_at (hk : 0<k) (A : Board n) (hi lo : ℝ) (leaf : List Rec) (t : Fin leaf.length) :
    let r := (edgeAt leaf t).1
    let a := (edgeAt leaf t).2
    let H := GapExecTree.restore (d:=d) (l:=l) hk A
    treeX H hi r = xCenter (H leaf) t.val hi ∧
    treeY H lo r = yCenter (H leaf) t.val lo ∧
    treeX H hi (a::r) = xCenter (H leaf) (t.val+1) hi ∧
    treeY H lo (a::r) = yCenter (H leaf) (t.val+1) lo := by
  dsimp only
  simp only [treeX,treeY,List.length_cons,edge_len]
  have pre := GapExecCenter.prefix_centers (pre_prefix hk A leaf t) hi lo
  have post := GapExecCenter.prefix_centers (post_prefix hk A leaf t) hi lo
  exact ⟨pre.1,pre.2,post.1,post.2⟩

theorem moves_at (hk : 0<k) (A : Board n) (leaf : List Rec) (t : Fin leaf.length) :
    let a := (edgeAt leaf t).2
    (GapExecTree.restore hk A leaf).xs t.val = empiricalMix hk a.2.1 ∧
    (GapExecTree.restore hk A leaf).ys t.val = empiricalMix hk a.2.2 := by
  dsimp only
  have edge := post_prefix hk A leaf t t.val (Nat.lt_succ_self _)
  have updateX :
      (GapExecTree.restore hk A ((edgeAt leaf t).2::(edgeAt leaf t).1)).xs t.val =
      empiricalMix hk (edgeAt leaf t).2.2.1 := by
    change (Function.update (GapExecTree.restore hk A (edgeAt leaf t).1).xs
      (edgeAt leaf t).1.length (empiricalMix hk (edgeAt leaf t).2.2.1)) t.val =
      empiricalMix hk (edgeAt leaf t).2.2.1
    rw [edge_len,Function.update_self]
  have updateY :
      (GapExecTree.restore hk A ((edgeAt leaf t).2::(edgeAt leaf t).1)).ys t.val =
      empiricalMix hk (edgeAt leaf t).2.2.2 := by
    change (Function.update (GapExecTree.restore hk A (edgeAt leaf t).1).ys
      (edgeAt leaf t).1.length (empiricalMix hk (edgeAt leaf t).2.2.2)) t.val =
      empiricalMix hk (edgeAt leaf t).2.2.2
    rw [edge_len,Function.update_self]
  exact ⟨edge.1.symm.trans updateX,edge.2.1.symm.trans updateY⟩

#print axioms centers_at
#print axioms moves_at
end Paper01.GapThresholdHistory
