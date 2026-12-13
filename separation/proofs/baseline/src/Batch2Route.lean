import Batch2View
import Batch2Scene

/-! One tape, one deterministic path for every grid input. -/
namespace Batch2.Run
open Lot BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {G : Type} {n T t u : ℕ} [NeZero n]
variable {A : G → Board n} {B K : ℕ} {a c : G} {x y : Raw n T}

abbrev Leaf (G : Type) (n T : ℕ) := Scene (Hist G n T) (Fin n)
abbrev Dice (G : Type) (n T : ℕ) := Leaf G n T × Leaf G n T
abbrev Tape (G : Type) (n T : ℕ) := Fin T → Dice G n T

def put (x : Raw n T) (t : ℕ) (m : Move n) : Raw n T :=
  fun i => if i.val=t then m else x i

def dice (d : Tape G n T) (t : ℕ) : Dice G n T :=
  if h : t < T then d ⟨t,h⟩ else default

def turn (A : G → Board n) (B K t : ℕ) (a : G) (x : Raw n T) (z : Dice G n T) : Move n :=
  let h := addr A B K (cut B K t x) a x
  let k := addr A B K t a x
  (play z.1 h k,play z.2 h k)

def roll (A : G → Board n) (B K : ℕ) (a : G) (d : Tape G n T) : ℕ → Raw n T
  | 0 => default
  | t+1 => let x := roll A B K a d t
           put x t (turn A B K t a x (dice d t))

def path (A : G → Board n) (B K : ℕ) (a : G) (d : Tape G n T) := roll A B K a d T

theorem turn_same (e : view A B K t a x = view A B K t c y) (z : Dice G n T) :
    turn A B K t a x z = turn A B K t c y z := by
  dsimp only [turn]
  rw [same_addr e,addr_iff.mpr e]

theorem trim_put (x : Raw n T) (s : Move n) (e : u ≤ t) :
    trim u (put x t s) = trim u x := by
  funext i
  by_cases h : i.val < u
  · simp [put,trim,h,ne_of_lt (h.trans_le e)]
  · simp [trim,h]

theorem trim_next (x : Raw n T) (ht : t < T) :
    trim (t+1) x = put (trim t x) t (step x t) := by
  funext i
  by_cases e : i.val = t
  · subst t
    simp [trim,put,step]
  · have h : i.val < t+1 ↔ i.val < t := by omega
    simp [trim,put,e,h]

variable (A B K a) (d : Tape G n T)
theorem roll_fixed (t : ℕ) : trim t (roll A B K a d t) = roll A B K a d t := by
  induction t with
  | zero => exact trim_zero _
  | succ t ih =>
    rw [roll]
    funext i
    by_cases hi : i.val=t
    · simp [trim,put,hi]
    have e : i.val < t+1 ↔ i.val < t := by omega
    simpa only [trim,put,if_neg hi,e] using congrFun ih i

theorem roll_trim (h : t ≤ u) : trim t (roll A B K a d u) = roll A B K a d t := by
  induction u, h using Nat.le_induction with
  | base => exact roll_fixed _ _ _ _ _ _
  | succ u h ih =>
    rw [roll]
    exact (trim_put _ _ h).trans ih

theorem path_trim (h : t ≤ T) : trim t (path A B K a d) = roll A B K a d t :=
  roll_trim _ _ _ _ _ h

theorem step_path (h : t < T) : step (path A B K a d) t =
    turn A B K t a (path A B K a d) (d ⟨t,h⟩) := by
  have eq : trim (t+1) (path A B K a d) = trim (t+1) (roll A B K a d (t+1)) :=
    (path_trim _ _ _ _ _ h).trans (roll_fixed _ _ _ _ _ _).symm
  rw [step_known eq (Nat.lt_succ_self _),roll,step_lt _ h]
  simp only [put,dice,dif_pos h]
  apply turn_same
  exact view_iff.mpr ⟨(roll_fixed _ _ _ _ _ _).trans (path_trim _ _ _ _ _ h.le).symm,
    self_mem _ _ _ _ _ _⟩

theorem past {i : Fin T} (hi : t ≤ i.val) (z : Dice G n T) :
    roll A B K a (Function.update d i z) t = roll A B K a d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : t < T := lt_trans hi i.isLt
    have ne : (⟨t,h⟩ : Fin T) ≠ i := by intro e;have := congrArg Fin.val e;dsimp at this;omega
    simp only [roll,ih (Nat.le_of_succ_le hi),dice,dif_pos h,Function.update_of_ne ne]

theorem shared {c : G} (ht : t ≤ T)
    (same : ∀ j < t, view A B K j a (path A B K a d) = view A B K j c (path A B K a d)) :
    trim t (path A B K a d) = trim t (path A B K c d) := by
  induction t with
  | zero => rw [trim_zero,trim_zero]
  | succ t ih =>
    have e := ih (Nat.le_of_succ_le ht) (fun j hj => same _ (Nat.lt_succ_of_lt hj))
    rw [trim_next _ ht,trim_next _ ht,e,step_path _ _ _ _ _ ht,step_path _ _ _ c _ ht]
    have f : view A B K t a (path A B K a d) = view A B K t c (path A B K c d) :=
      (same _ (Nat.lt_succ_self _)).trans (view_iff.mpr ⟨e,self_mem _ _ _ _ _ _⟩)
    rw [turn_same f]

theorem coupled {c : G} (ht : t ≤ T) (h : c ∈ compat A B K t a (path A B K a d)) :
    view A B K t a (path A B K a d) = view A B K t c (path A B K c d) := by
  have e : view A B K t a (path A B K a d) = view A B K t c (path A B K a d) :=
    view_iff.mpr ⟨rfl,h⟩
  exact view_iff.mpr ⟨shared _ _ _ _ _ ht (fun _ hj => nested e hj.le),h⟩

#print axioms step_path
#print axioms past
#print axioms coupled
end
end Batch2.Run

