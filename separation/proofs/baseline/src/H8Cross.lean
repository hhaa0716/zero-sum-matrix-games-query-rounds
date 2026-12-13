import V2Linear

namespace Matched.Rare
open Paper01 Paper01.PathCollision Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {m n : ℕ} {s Q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Loc (n m : ℕ) := Fin n → Fin m
def holes (j : Fin m ↪ Fin n) (f : Loc n m) : Board n :=
  fun c => decide (c.2 ≠ j (f c.1))
def filled (j : Fin m ↪ Fin n) (f : Loc n m) (i : Fin n) : Board n :=
  fun c => if c.1=i then true else holes j f c
def mark (a : RuleB n) (R : ℕ) (A : Board n) (c : Cell n) :=
  c ∈ addresses (history a R A)

theorem avoid (a : RuleB n) (R : ℕ) (j : Fin m ↪ Fin n)
    (f : Loc n m) (i : Fin n) (k l : Fin m)
    (h : ¬mark a R (holes j (Function.update f i k)) (i,j l))
    (g : ¬mark a R (holes j (Function.update f i l)) (i,j k)) :
    history a R (holes j (Function.update f i k)) = history a R (filled j f i) ∧
      history a R (holes j (Function.update f i l)) = history a R (filled j f i) := by
  let B := fun x => holes j (Function.update f i x)
  let C := filled j f i
  have eq (x : Fin m) (c : Cell n) (ne : c ≠ (i,j x)) : B x c = C c := by
    rcases c with ⟨r,b⟩
    by_cases e : r=i
    · subst r
      have y : b ≠ j x := fun p => ne (by rw [p])
      simp [B,C,filled,holes,y]
    · simp [B,C,filled,holes,e]
  induction R with
  | zero => exact ⟨rfl,rfl⟩
  | succ R ih =>
    have h' : (i,j l) ∉ addresses (history a R (B k)) ∪ (a R (history a R (B k))).toFinset :=
      (addrExtend _ _ _).subst (motive:=fun S => (i,j l) ∉ S) h
    have g' : (i,j k) ∉ addresses (history a R (B l)) ∪ (a R (history a R (B l))).toFinset :=
      (addrExtend _ _ _).subst (motive:=fun S => (i,j k) ∉ S) g
    obtain ⟨x,y⟩ := ih (fun u => h' (mem_union_left _ u)) (fun u => g' (mem_union_left _ u))
    change history a R (B k) = history a R C at x
    change history a R (B l) = history a R C at y
    rw [x] at h'
    rw [y] at g'
    have step (r : Fin m) (e : history a R (B r) = history a R C)
        (ne : (i,j r) ∉ addresses (history a R C) ∪ (a R (history a R C)).toFinset) :
        history a (R+1) (B r) = history a (R+1) C := by
      change extendH (history a R (B r)) (a R (history a R (B r))) (B r) =
        extendH (history a R C) (a R (history a R C)) C
      rw [e]
      exact extendAgree _ _ (fun c hc => eq r c (fun e => ne (e ▸ hc)))
    exact ⟨step k x g',step l y h'⟩

theorem strong (j : Fin m ↪ Fin n) (f : Loc n m) (i : Fin n) :
    1 ≤ value (filled j f i) := by
  apply (bounds_value (x:=pureRow i) ?_ (bounds01 _ (pureRow i)).2).1
  intro l
  simp only [mean,pureRow,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  simp [table,filled,val]

theorem mild [NeZero m] (j : Fin m ↪ Fin n) (f : Loc n m) :
    value (holes j f) ≤ 1-1/(m:ℝ) := by
  let v := fun i : Fin n => if i ∈ univ.image j then (m:ℝ)⁻¹ else 0
  have h : ∑ i, v i = 1 := by
    simp only [v,← sum_filter]
    rw [show univ.filter (fun i => i ∈ univ.image j) = univ.image j by ext;simp]
    simp [card_image_of_injective _ j.injective]
  let y : Mix (Fin n) := ⟨v,fun i => by unfold v;split <;> positivity,h⟩
  apply (bounds_value (bounds01 _ y).1 (y:=y) ?_).2
  intro i
  have he (c : Fin n) : v c * table (holes j f) i c =
      v c - if c = j (f i) then v c else 0 := by
    by_cases e : c = j (f i) <;> simp [e,table,holes,val]
  change (∑ c, v c * table (holes j f) i c) ≤ _
  simp only [he,sum_sub_distrib,h,sum_ite_eq',mem_univ,if_true]
  simp [v,one_div]

#print axioms avoid
#print axioms strong
#print axioms mild
end
end Matched.Rare

