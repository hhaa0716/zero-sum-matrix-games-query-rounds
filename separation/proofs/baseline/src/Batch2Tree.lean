import Batch2Law

/-! The policy-dependent continuation of a fixed marked prefix. -/
namespace Batch2.Run
open Lot BinaryReduction.FrontTwoBatch
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
variable {G : Type} {n T t : ℕ} [NeZero n]

abbrev Comparator (G : Type) (n T : ℕ) :=
  Bool → G → Raw n T → stdSimplex ℝ (Fin n)

def tree (A : G → Board n) (B K : ℕ) (X : Comparator G n T) (s : Bool) (a : G) :
    ℕ → Raw n T → Plan (Key G n T) (Fin n)
  | 0, x => .leaf (X s a x).val (X s a x).property
  | r+1, x =>
    let t := T-(r+1)
    let h := addr A B K (cut B K t x) a x
    let k := addr A B K t a x
    .node (false,h) (false,k) (fun i => .node (true,h) (true,k)
      (fun j => tree A B K X s a r (put x t (i,j))))

def forest (A : G → Board n) (B K : ℕ) (X : Comparator G n T) (k : Key G n T) (a : G) :=
  tree A B K X k.1 a (T-k.2.1.val) k.2.2.1

def C (k : Key G n T) (a : G) := decide (a ∈ k.2.2.2)

variable [Fintype G] {v : Table G n T}
variable (hv : ∀ h, Prob (v h)) (A : G → Board n) (B K : ℕ) (X : Comparator G n T) (s : Bool) (a : G)
include hv

theorem tree_step (x : Raw n T) (i : Fin n) {r t : ℕ} (e : t + (r+1) = T) :
    (tree A B K X s a (r+1) x).run v i =
      E (kernelDice v) (fun z =>
        (tree A B K X s a r (put x t (turn A B K t a x z))).run v i) := by
  rw [tree,show T-(r+1) = t by omega]
  exact (turn_law hv A B K t a x
    (fun m => (tree A B K X s a r (put x t m)).run v i)).symm

theorem renew (i : Fin n) {r t : ℕ} (e : t + (r+1) = T) (g : Raw n T → ℝ) :
    E (draw v) (fun d => g (roll A B K a d t) *
      (tree A B K X s a r (roll A B K a d (t+1))).run v i) =
    E (draw v) (fun d => g (roll A B K a d t) *
      (tree A B K X s a (r+1) (roll A B K a d t)).run v i) := by
  have ht : t < T := by omega
  have eq (d : Tape G n T) : roll A B K a d (t+1) =
      put (roll A B K a d t) t (step (path A B K a d) t) := by
    rw [← path_trim _ _ _ _ _ ht,trim_next _ ht,path_trim _ _ _ _ _ ht.le]
  simp only [eq]
  apply (refresh hv A B K a ht
    (fun x m => g x * (tree A B K X s a r (put x t m)).run v i)).trans
  apply congrArg (E (draw v))
  funext d
  rw [E_mul,tree_step hv _ _ _ _ _ _ _ _ e]

theorem future_law (i : Fin n) {r t : ℕ} (e : t+r=T) (g : Raw n T → ℝ) :
    E (draw v) (fun d => g (roll A B K a d t) * (X s a (path A B K a d)).val i) =
    E (draw v) (fun d => g (roll A B K a d t) *
      (tree A B K X s a r (roll A B K a d t)).run v i) := by
  induction r generalizing t g with
  | zero =>
    rw [Nat.add_zero] at e
    subst t
    rfl
  | succ r ih =>
    have j := ih (t:=t+1) (by omega) (fun x => g (trim t x))
    simp only [fun d => roll_trim A B K a d (Nat.le_succ t)] at j
    exact j.trans (renew hv A B K X s a i e g)

theorem continuation_law (i : Fin n) (ht : t ≤ T) (h : Hist G n T) :
    E (draw v) (fun d => if addr A B K t a (path A B K a d) = h
        then (X s a (path A B K a d)).val i else 0) =
    E (draw v) (fun d => if addr A B K t a (path A B K a d) = h
        then (forest A B K X (s,h) a).run v i else 0) := by
  let g := fun x : Raw n T => if addr A B K t a x = h then (1:ℝ) else 0
  have f := future_law hv A B K X s a i (t:=t) (r:=T-t) (by omega) g
  have ge (d : Tape G n T) : g (roll A B K a d t) =
      if addr A B K t a (path A B K a d) = h then (1:ℝ) else 0 := by
    unfold g
    rw [← path_trim _ _ _ _ _ ht,addr_trim _ _ _ _ _ le_rfl]
  simp only [ge,ite_mul,one_mul,zero_mul] at f
  apply f.trans
  apply congrArg (E (draw v))
  funext d
  by_cases eh : addr A B K t a (path A B K a d) = h
  · rw [if_pos eh,if_pos eh,← eh]
    simp only [forest,addr,min_eq_left ht,path_trim _ _ _ _ _ ht]
  · rw [if_neg eh,if_neg eh]

#print axioms renew
#print axioms future_law
#print axioms continuation_law
end
end Batch2.Run

