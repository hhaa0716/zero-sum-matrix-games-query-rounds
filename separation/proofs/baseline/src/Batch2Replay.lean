import Batch2Law

/-! State representation of the deterministic machine. Its state only
needs to keep one completion of the observed public history. On a fixed
tape it can recompute the marked path on that completion. -/
namespace Batch2.Run
open Lot BinaryReduction.FrontTwoBatch
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section

structure Replay (G : Type) (n T B K : ℕ) where
  A : G → Board n
  d : Tape G n T

namespace Replay
variable {G : Type} {n T B K : ℕ} [NeZero n]
variable (r : Replay G n T B K)

def route (a : G) := path r.A B K a r.d
def time (b : ℕ) (a : G) := begin B K (r.route a) b
def place (b : ℕ) (a : G) := addr r.A B K (r.time b a) a (r.route a)
def sync (b : ℕ) (a c : G) :=
  r.time b a = r.time b c ∧ r.place b a = r.place b c

def askAt (b : ℕ) (g : G) (s : Bool) (j : ℕ) :=
  ((pick s (dice r.d (r.time b g+j))) (r.place b g)).1
def propose (b : ℕ) (g : G) (s : Bool) (l : Fin (2*B)) :=
  if l.val < B then (r.askAt b g s l.val).1 else (r.askAt b g s (l.val-B)).2
def deferred (b : ℕ) (g : G) (s : Bool) (l : Fin B) :=
  (pick s (step (r.route g) (r.time b g+l.val))).1

variable {r} {a c g : G} {b : ℕ}

theorem sync.viewEq (h : r.sync b a c) :
    view r.A B K (r.time b a) a (r.route a) = view r.A B K (r.time b a) c (r.route c) := by
  have e := h.2
  unfold place at e
  rw [← h.1] at e
  exact addr_iff.mp e

theorem sync.symm (h : r.sync b a c) : r.sync b c a := ⟨h.1.symm,h.2.symm⟩
theorem sync.trans (h : r.sync b a c) (e : r.sync b c g) : r.sync b a g :=
  ⟨h.1.trans e.1,h.2.trans e.2⟩

theorem sync.compatible (h : r.sync b a c) :
    c ∈ compat r.A B K (r.time b a) a (r.route a) := (view_iff.mp h.viewEq).2

theorem sync_of (f : c ∈ compat r.A B K (r.time b a) a (r.route a)) :
    r.sync b a c := by
  have e := coupled r.A B K a r.d (Clock.horizon T B K _ b) f
  have time : r.time b a = r.time b c := begin_known (view_iff.mp e).1 le_rfl
  refine ⟨time,?_⟩
  unfold place;rw [← time];exact addr_iff.mpr e

theorem sync_zero (r : Replay G n T B K) (a c : G) : r.sync 0 a c :=
  sync_of (fun _ h => False.elim (Nat.not_lt_zero _ h))

theorem pick_turn (A : G → Board n) (B K t : ℕ) (a : G) (x : Raw n T)
    (z : Dice G n T) (s : Bool) :
    pick s (turn A B K t a x z) =
      play (pick s z) (addr A B K (cut B K t x) a x) (addr A B K t a x) := by
  cases s <;> rfl

variable [Fintype G] {v : Table G n T}

theorem in_proposal (hv : ∀ k, Prob (v k)) (hd : 0 < draw v r.d)
    (align : r.sync b a g) {j : ℕ} (lo : r.time b a ≤ j) (hi : j < r.time (b+1) a)
    (s : Bool) (ordinary : (pick s (step (r.route a) j)).2 = false) :
    ∃ l, r.propose b g s l = (pick s (step (r.route a) j)).1 := by
  have ht : j < T := hi.trans_le (Clock.horizon _ _ _ _ _)
  have len : r.time (b+1) a ≤ r.time b a + B := Clock.length _ _ _ _ _
  let k := j-r.time b a
  have hk : k < B := by unfold k;omega
  have eq : r.time b g + k = j := by rw [← align.1];unfold k;omega
  let i : Fin T := ⟨j,ht⟩
  let u := addr r.A B K j a (r.route a)
  have e : pick s (step (r.route a) j) = play (pick s (r.d i)) (r.place b g) u := by
    unfold route
    rw [step_path _ _ _ _ _ ht,pick_turn,
      cut_interval (x:=path r.A B K a r.d) (B:=B) (K:=K) (b:=b) lo hi,← align.2]
    rfl
  have draft : r.askAt b g s k = ((pick s (r.d i)) (r.place b g)).1 := by
    unfold askAt;rw [eq,dice,dif_pos ht]
  rw [e] at ordinary ⊢
  have ok := covered (fun h => hv (s,h)) (side_pos hv hd s i) (r.place b g) u ordinary
  rcases ok with h | h
  · refine ⟨⟨k,by omega⟩,?_⟩
    simp only [propose,if_pos hk,draft,h]
  · refine ⟨⟨B+k,by omega⟩,?_⟩
    simp only [propose,if_neg (show ¬B+k<B by omega),Nat.add_sub_cancel_left,draft,h]

#print axioms sync_of
#print axioms in_proposal
end Replay
end
end Batch2.Run

