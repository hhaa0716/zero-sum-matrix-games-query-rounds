import RatioSuccess
import Batch2Lot
import Batch2Grid

/-! A finite private tape for the direct proof. Each time has a table
    indexed by side and its own strict reward prefix. The first side uses
    snapped payoffs and the second takes complements after snapping. -/
namespace Review.Manuscript.Direct
open Batch2 PaperOnline BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096
variable {n J T : ℕ}

abbrev Key (n J T : ℕ) := Bool × (Σ t : Fin T, Fin t.val → Fin n → Fin (J+1))
abbrev Die (n J T : ℕ) := Key n J T → Fin n
abbrev Tape (n J T : ℕ) := Fin T → Die n J T

def value (x : Fin (J+1)) : ℝ := ((x.val : ℚ) / (J:ℚ) : ℚ)

def prob (p : Policy (Fin n) T) (k : Key n J T) : Fin n → ℝ :=
  (p k.2.1 (fun u i => if k.1 then 1 - value (k.2.2 u i) else value (k.2.2 u i))).val

theorem prob_ok (p : Policy (Fin n) T) (k : Key n J T) : Prob (prob p k) :=
  (p k.2.1 (fun u i => if k.1 then 1 - value (k.2.2 u i) else value (k.2.2 u i))).property

def mass (p : Policy (Fin n) T) : Tape n J T → ℝ :=
  Lot.family (fun _ : Fin T => Lot.family (prob (J:=J) p))

theorem mass_ok (p : Policy (Fin n) T) : Prob (mass (J:=J) p) :=
  Lot.family_prob (fun _ : Fin T => Lot.family_prob (prob_ok p))

abbrev Move (n : ℕ) := Fin n × Fin n
def keyPair (A : Grid n J) (t : Fin T) (h : Fin t.val → Move n) :
    Key n J T × Key n J T :=
  ((false,⟨t,fun u i => A (i,(h u).2)⟩),(true,⟨t,fun u j => A ((h u).1,j)⟩))

def turn (A : Grid n J) (w : Tape n J T) (t : Fin T) : Move n :=
  let k := keyPair A t (fun j => turn A w ⟨j.val,j.isLt.trans t.isLt⟩)
  (w t k.1,w t k.2)
termination_by t.val
decreasing_by exact j.isLt

def keys (A : Grid n J) (w : Tape n J T) (t : Fin T) :=
  keyPair A t (fun j => turn A w ⟨j.val,j.isLt.trans t.isLt⟩)

theorem turn_eq (A : Grid n J) (w : Tape n J T) (t : Fin T) :
    turn A w t = (w t (keys A w t).1,w t (keys A w t).2) := by
  rw [turn]
  rfl

def Agree (A B : Grid n J) (w : Tape n J T) (t : Fin T) : Prop :=
  ∀ u < t, ∀ i, A (i,(turn A w u).2) = B (i,(turn A w u).2) ∧
    A ((turn A w u).1,i) = B ((turn A w u).1,i)

theorem keys_eq (A B : Grid n J) (w v : Tape n J T) (t : Fin T)
    (h : Agree A B w t) (e : ∀ u < t, w u = v u) :
    keys A w t = keys B v t := by
  induction t using WellFounded.induction (measure (fun t : Fin T => t.val)).wf with
  | h t ih =>
    have prev (j : Fin t.val) :
        turn A w ⟨j.val,j.isLt.trans t.isLt⟩ = turn B v ⟨j.val,j.isLt.trans t.isLt⟩ := by
      let u : Fin T := ⟨j.val,j.isLt.trans t.isLt⟩
      have hj : u < t := j.isLt
      have ek := ih u hj (fun i hi => h i (hi.trans hj)) (fun i hi => e i (hi.trans hj))
      change turn A w u = turn B v u
      rw [turn_eq,turn_eq B,ek,e u hj]
    unfold keys keyPair
    dsimp only
    congr 4
    all_goals
      funext j i
      rw [←prev j]
    · exact (h _ j.isLt i).1
    · exact (h _ j.isLt i).2

theorem stable (A : Grid n J) (w : Tape n J T) (t : Fin T) (z : Die n J T) :
    keys A (Function.update w t z) t = keys A w t :=
  keys_eq _ _ _ _ _ (fun _ _ _ => ⟨rfl,rfl⟩) (fun _ h => Function.update_of_ne h.ne _ _)

#print axioms stable
end
end Review.Manuscript.Direct