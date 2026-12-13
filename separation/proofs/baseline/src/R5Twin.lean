import R5Deep
import RandomTransfer

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)


/-- At time 2j expose the whole live region on row j. At time
2j+1 expose the jth split. No joint injectivity of the hidden rows
is needed. -/
def scene (t : ℕ) : Mask n :=
  if h : t/2 < r then
    if t%2=0 then fake C I W ⟨t/2,h⟩ else past C I W (t/2+1)
  else past C I W r

def paint (A : Mask n) : Board n := fun c => decide (A c)
def echo (t : ℕ) := bit (paint (scene C I W t))
def pathAt (ask : RuleB n) (t : ℕ) := run ask (echo C I W) t

theorem path_row (ask : RuleB n) (l : Fin r) (i : Fin n) (ht : t ≤ 2*l.val) :
    pathAt C (Function.update I l i) W ask t = pathAt C I W ask t := by
  symm
  apply run_eq_on_simulated_queries
  intro u hu c _
  have h : u/2 < r := by omega
  unfold echo scene
  rw [dif_pos h,dif_pos h]
  split
  · rw [fake_row C I W _ l (by dsimp;omega)]
  · rw [past_row C I W l (by omega)]

theorem path_digit (ask : RuleB n) (l : Fin r) (i : Fin z) (ht : t ≤ 2*l.val+1) :
    pathAt C I (Function.update W l i) ask t = pathAt C I W ask t := by
  symm
  apply run_eq_on_simulated_queries
  intro u hu c _
  have h : u/2 < r := by omega
  unfold echo scene
  rw [dif_pos h,dif_pos h]
  split
  · have eq : fake C I (Function.update W l i) ⟨u/2,h⟩ = fake C I W ⟨u/2,h⟩ := by
      ext c
      unfold fake zoneAt
      rw [past_digit C I W l (by dsimp;omega),live_update C W l (by dsimp;omega)]
    rw [eq]
  · rw [past_digit C I W l (by omega)]

def owns (b : Fin n) (l : Fin r) :=
  live C W l.val b ∧ (C b l ≠ W l ∨ l.val+1=r)

/-- Choose one representative for the unique layer at which column b is
lost. On a surviving column this is the last layer. -/
def owner (b : Fin n) (defaultLayer : Fin r) : Fin r :=
  if h : ∃ l, owns C W b l then h.choose else defaultLayer

theorem owned (b : Fin n) (l l₀ : Fin r) (h : owns C W b l) :
    owner C W b l₀ = l := by
  have e : ∃ l, owns C W b l := ⟨l,h⟩
  unfold owner
  rw [dif_pos e]
  have y := e.choose_spec
  apply Fin.ext
  rcases lt_trichotomy e.choose.val l.val with a|a|a
  · have := y.2.resolve_left (not_not.mpr (h.1 _ a))
    omega
  · exact a
  have := h.2.resolve_left (not_not.mpr (y.1 _ a))
  omega

def boardAt (L : Fin r) (u : Bool) := if u then fake C I W L else past C I W r

theorem mismatch (L : Fin r) (hL : L.val+1=r) (u : Bool) (a : Fin r) (ha : t/2=a.val) (ht : t+1<2*r)
    (c : Cell n) (err : echo C I W t c ≠ bit (paint (boardAt C I W L u)) c) :
    C c.2 a = W a ∧
    ((t ≤ 2*a.val ∧ c.1=I a) ∨
    (t ≤ 2*(owner C W c.2 a).val ∧ c.1=I (owner C W c.2 a))) := by
  have ne : ¬(scene C I W t c ↔ boardAt C I W L u c) := by
    intro e;apply err;simp [echo,bit,paint,e]
  have sub : ∀ j : Fin r, j.val ≤ a.val → c.1=I j → live C W j.val c.2 →
      C c.2 j ≠ W j → boardAt C I W L u c := by
    intro j hj eq v d
    unfold boardAt
    split
    · apply past_le
      exact ⟨j,by omega,eq,v,d⟩
    exact ⟨j,j.isLt,eq,v,d⟩
  have incl (P : boardAt C I W L u c) :
      ∃ l : Fin r, c.1=I l ∧ owns C W c.2 l ∧ (C c.2 l ≠ W l ∨ u=true) := by
    unfold boardAt at P
    split at P
    · rcases P with ⟨j,_,b,v,d⟩|⟨b,v⟩
      · exact ⟨j,b,⟨v,Or.inl d⟩,Or.inl d⟩
      exact ⟨L,b,⟨v,Or.inr hL⟩,Or.inr (by assumption)⟩
    obtain ⟨j,_,b,v,d⟩ := P
    exact ⟨j,b,⟨v,Or.inl d⟩,Or.inl d⟩
  have h : t/2 < r := by omega
  unfold scene at ne
  rw [dif_pos h,show (⟨t/2,h⟩:Fin r) = a by exact Fin.ext ha,ha] at ne
  by_cases p : boardAt C I W L u c
  · obtain ⟨l,b,v,d⟩ := incl p
    by_cases late : a.val < l.val
    · exact ⟨v.1 a late,Or.inr (by rw [owned C W c.2 l a v];exact ⟨by omega,b⟩)⟩
    exfalso; apply ne
    refine iff_of_true ?_ p
    split
    · rcases lt_or_eq_of_le (le_of_not_gt late) with x|x
      · exact Or.inl ⟨l,x,b,v.1,v.2.resolve_right (by omega)⟩
      obtain rfl := Fin.ext x; exact Or.inr ⟨b,v.1⟩
    rcases v.2 with e|e
    · exact ⟨l,by omega,b,v.1,e⟩
    omega
  have x := of_not_not (fun e => ne (iff_of_false e p))
  split at x
  · rcases x with ⟨j,hj,b,v,d⟩|⟨b,v⟩
    · exact (p (sub j hj.le b v d)).elim
    exact ⟨by by_contra e;exact p (sub a le_rfl b v e),Or.inl ⟨by omega,b⟩⟩
  obtain ⟨j,hj,b,v,d⟩ := x
  exact (p (sub j (by omega) b v d)).elim

#print axioms path_row
#print axioms path_digit
#print axioms mismatch

end
end RoundBudget

