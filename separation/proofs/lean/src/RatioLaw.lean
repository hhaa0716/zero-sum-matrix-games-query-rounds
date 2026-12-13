import RatioDice

/-! Conditional marginals of the finite tape. The table queried at time t
    is indexed by a key invariant under arbitrary replacement at time t.
    This makes resampling exact even for an adaptive pair of lists. -/
namespace Review.Manuscript.Direct
open Batch2 PaperOnline BinaryReduction.FrontTwoBatch Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096
variable {n J T : ℕ}

theorem marginal (p : Policy (Fin n) T) (t : Fin T)
    (k l : Tape n J T → Key n J T) (z : Tape n J T → Fin n)
    (x y : Tape n J T → Mix (Fin n))
    (hk : ∀ w a, k (Function.update w t a) = k w)
    (hl : ∀ w a, l (Function.update w t a) = l w)
    (hz : ∀ w, z w = w t (k w))
    (hx : ∀ w, (x w).val = prob p (k w)) (hy : ∀ w, (y w).val = prob p (l w)) :
    Marginal (mass p) z x y := by
  intro f
  let q := prob (J:=J) p
  let r := fun _ : Fin T => Lot.family q
  have hr (i : Fin T) : Prob (r i) := Lot.family_prob (prob_ok p)
  change E (Lot.family r) _ = E (Lot.family r) _
  rw [Lot.resample hr t]
  apply congrArg (E (Lot.family r))
  funext w
  have ex (a : Die n J T) : x (Function.update w t a) = x w := by
    apply Subtype.ext
    rw [hx,hk,hx]
  have ey (a : Die n J T) : y (Function.update w t a) = y w := by
    apply Subtype.ext
    rw [hy,hl,hy]
  simp only [ex,ey,hz,hk,Function.update_self,hx]
  exact Lot.coordinate (prob_ok p) (k w) (f (x w) (y w))

def rr (A : Grid n J) (w : Tape n J T) (t : Fin T) := (turn A w t).1
def cc (A : Grid n J) (w : Tape n J T) (t : Fin T) := (turn A w t).2

theorem draw_law (p : Policy (Fin n) T) (A : Grid n J) :
    Law (mass p) (realGame (board A)) p (rr A) (cc A) := by
  intro t
  let k := fun w => (keys A w t).1
  let l := fun w => (keys A w t).2
  have hk (w : Tape n J T) a : k (Function.update w t a) = k w :=
    congrArg Prod.fst (stable A w t a)
  have hl (w : Tape n J T) a : l (Function.update w t a) = l w :=
    congrArg Prod.snd (stable A w t a)
  constructor
  · exact marginal p t k l _ _ _ hk hl (fun w => congrArg Prod.fst (turn_eq A w t))
      (fun _ => rfl) (fun _ => rfl)
  · exact marginal p t l k _ _ _ hl hk (fun w => congrArg Prod.snd (turn_eq A w t))
      (fun _ => rfl) (fun _ => rfl)

def row (w : Tape n J T) (A : Board n) := rr (grid J A) w
def col (w : Tape n J T) (A : Board n) := cc (grid J A) w

theorem causal (w : Tape n J T) (A B : Board n) (t : Fin T)
    (h : ∀ u : Fin T, u < t →
      (∀ j, A (row w A u,j) = B (row w A u,j)) ∧
      (∀ i, A (i,col w A u) = B (i,col w A u))) :
    row w A t = row w B t ∧ col w A t = col w B t := by
  have ag : Agree (grid J A) (grid J B) w t := by
    intro u hu i
    exact ⟨congrArg (snap J) ((h u hu).2 i),congrArg (snap J) ((h u hu).1 i)⟩
  have e : turn (grid J A) w t = turn (grid J B) w t := by
    rw [turn_eq,turn_eq (grid J B),keys_eq _ _ _ _ _ ag (fun _ _ => rfl)]
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

#print axioms draw_law
#print axioms causal
end
end Review.Manuscript.Direct