import Batch2Route

namespace Batch2.Run
open Finset Lot BinaryReduction.FrontTwoBatch
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 160000
noncomputable section
variable {G : Type} {n T B K t : ℕ} [NeZero n]
variable {A : G → Board n} {a c : G} {x y : Raw n T}

instance histEnum {G : Type} [Fintype G] {n T : ℕ} : Fintype (Hist G n T) := inferInstance
instance histEq {G : Type} {n T : ℕ} : DecidableEq (Hist G n T) := Classical.typeDecidableEq _

abbrev Key (G : Type) (n T : ℕ) := Bool × Hist G n T
abbrev Table (G : Type) (n T : ℕ) := Key G n T → Fin n → ℝ

variable [Fintype G] {v : Table G n T}

def coins (v : Table G n T) (s : Bool) := scene (fun h => v (s,h))
def kernelDice (v : Table G n T) := joint (coins v false) (fun _ => coins v true)
def draw (v : Table G n T) := family (fun _ : Fin T => kernelDice v)

omit [NeZero n] in
theorem coins_prob (hv : ∀ h, Prob (v h)) (s : Bool) : Prob (coins v s) :=
  scene_prob (fun h => hv (s,h))

omit [NeZero n] in
theorem dice_prob (hv : ∀ h, Prob (v h)) : Prob (kernelDice v) :=
  joint_prob (coins_prob hv false) (fun _ => coins_prob hv true)

omit [NeZero n] in
theorem draw_prob (hv : ∀ h, Prob (v h)) : Prob (draw v) :=
  family_prob (I:=Fin T) (A:=Dice G n T) (p:=fun _ => kernelDice v) (fun _ => dice_prob hv)

omit [NeZero n] in
theorem side_pos (hv : ∀ h, Prob (v h)) {d : Tape G n T} (hd : 0 < draw v d)
    (s : Bool) (i : Fin T) : 0 < coins v s (pick s (d i)) := by
  have e := pos_coord (fun _ => (dice_prob hv).1) hd i
  cases s
  · exact pos_of_mul_pos_left e ((coins_prob hv true).1 _)
  · exact pos_of_mul_pos_right e ((coins_prob hv false).1 _)

theorem turn_law (hv : ∀ h, Prob (v h)) (A : G → Board n) (B K t : ℕ) (a : G)
    (x : Raw n T) (f : Move n → ℝ) :
    let h := addr A B K (cut B K t x) a x
    let k := addr A B K t a x
    E (kernelDice v) (fun z => f (turn A B K t a x z)) =
    E (flagged (v (false,h)) (v (false,k))) (fun r =>
      E (flagged (v (true,h)) (v (true,k))) (fun c => f (r,c))) := by
  intro h k
  rw [kernelDice,Lot.split]
  apply Eq.trans _ (scene_law (fun x => hv (false,x)) h k (fun r =>
    E (flagged (v (true,h)) (v (true,k))) (fun c => f (r,c))))
  apply congrArg (E (coins v false))
  funext z
  exact scene_law (fun x => hv (true,x)) h k (fun c => f (play z h k,c))

theorem mark_law (hv : ∀ h, Prob (v h)) (A : G → Board n) (B K t : ℕ) (a : G)
    (x : Raw n T) (s : Bool) (f : Action n → ℝ) :
    let h := addr A B K (cut B K t x) a x
    let k := addr A B K t a x
    E (kernelDice v) (fun z => f (pick s (turn A B K t a x z))) =
    E (flagged (v (s,h)) (v (s,k))) f := by
  intro h k
  have e := turn_law hv A B K t a x (fun m => f (pick s m))
  apply e.trans
  have p (s : Bool) : Prob (flagged (v (s,h)) (v (s,k))) :=
    flag_prob (hv _) (hv _)
  cases s
  · exact congrArg (E (flagged (v (false,h)) (v (false,k))))
      (funext fun r => E_const (p true) (f r))
  · exact E_const (p false) (E (flagged (v (true,h)) (v (true,k))) f)

theorem refresh (hv : ∀ h, Prob (v h)) (A : G → Board n) (B K : ℕ) (a : G)
    (ht : t < T) (f : Raw n T → Move n → ℝ) :
    E (draw v) (fun d => f (roll A B K a d t) (step (path A B K a d) t)) =
    E (draw v) (fun d => E (kernelDice v) (fun z =>
      f (roll A B K a d t) (turn A B K t a (roll A B K a d t) z))) := by
  have eq (d : Tape G n T) : step (path A B K a d) t =
      turn A B K t a (roll A B K a d t) (d ⟨t,ht⟩) := by
    rw [step_path _ _ _ _ _ ht]
    exact turn_same (view_iff.mpr
      ⟨(path_trim _ _ _ _ _ ht.le).trans (roll_fixed _ _ _ _ _ _).symm,self_mem _ _ _ _ _ _⟩) _
  simp only [eq]
  apply (resample (p:=fun _ : Fin T => kernelDice v) (fun _ => dice_prob hv) ⟨t,ht⟩
    (fun d => f (roll A B K a d t) (turn A B K t a (roll A B K a d t) (d ⟨t,ht⟩)))).trans
  simp only [fun d z => past A B K a d (i:=⟨t,ht⟩) le_rfl z,Function.update_self]
  rfl

#print axioms side_pos
#print axioms turn_law
#print axioms refresh
end
end Batch2.Run

