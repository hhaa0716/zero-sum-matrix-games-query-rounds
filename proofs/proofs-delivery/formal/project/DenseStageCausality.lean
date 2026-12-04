import DenseBasicTrace

/-! Indistinguishability of the *actual* capped stage. Agreement need only
hold on the batches issued on the first input, including all early exits.
The schedule and the output then coincide on the second input. -/
namespace Paper01.Upper.DenseStageCausality
open Finset DenseStage DenseStageAnswer DenseBasicTrace
open scoped Classical
noncomputable section

variable {n N k : ℕ}

def Agree (A A' : Matrix n) (b : Batch n) : Prop :=
  ∀ i j, (i,j) ∈ b → A i j = A' i j

def ReadAgree (A A' : Matrix n) (batches : List (Batch n)) : Prop :=
  ∀ b ∈ batches, Agree A A' b

def RowAgree (A A' : Matrix n) (B : Set (Fin n)) : Prop :=
  ∀ i ∈ B, ∀ j, A i j = A' i j

theorem known_feasible_eq {A A' : Matrix n} {B : Set (Fin n)} (v : ℝ) (hb : RowAgree A A' B) :
    RestrictedSolve.feasible A B v = RestrictedSolve.feasible A' B v := by
  apply (RestrictedSolve.observed_problem (A:=A) (A':=A') B ∅ v ?_).2
  intro i j hi
  exact hb i (hi.elim id False.elim) j

/-- The reference for drawing the first batch is determined before those
columns are read; the two empirical sampling laws are fixed before the
empirical batch is answered. -/
theorem center_opt_before_draws {A A' : Matrix n} {B : Set (Fin n)} (tape : Tape n N k)
    (v δ : ℝ) (L t : ℕ) (hb : RowAgree A A' B) :
    (localData A B tape v δ L t).center = (localData A' B tape v δ L t).center ∧
    (Agree A A' (coverBatch tape t) →
      (localData A B tape v δ L t).opt = (localData A' B tape v δ L t).opt) := by
  refine ⟨congrArg (Paper01.DensePotential.selectCenter L) (known_feasible_eq v hb), ?_⟩
  intro hc
  have hp := RestrictedSolve.pick_agrees (A:=A) (A':=A') B (Set.range (tape.covered t)) (v+δ) (by
    intro i j hj
    rcases hj with h | ⟨u,rfl⟩
    · exact hb i h j
    · exact hc i _ (mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩))
  simp only [localData,hp]

theorem local_read_eq {A A' : Matrix n} {B : Set (Fin n)} (tape : Tape n N k)
    (v δ : ℝ) (L t : ℕ) (hb : RowAgree A A' B)
    (hc : Agree A A' (coverBatch tape t)) (he : Agree A A' (empiricalBatch tape t)) :
    localData A B tape v δ L t = localData A' B tape v δ L t := by
  apply localData_agrees
  intro i j h
  rcases h with h | ⟨u,rfl⟩ | ⟨u,rfl⟩
  · exact hb i h j
  · exact hc i _ (mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩)
  · exact he i _ (mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩)))

theorem colAnswer_eq {A A' : Matrix n} (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L t : ℕ)
    (prior : ∀ u<t, atStep A initial tape v δ L u = atStep A' initial tape v δ L u) :
    colAnswer A initial tape v δ L t = colAnswer A' initial tape v δ L t := by
  let d := atStep A initial tape v δ L
  let d' := atStep A' initial tape v δ L
  have hys : (fun u : Fin t => (d u).opt.columns) = fun u : Fin t => (d' u).opt.columns :=
    funext fun u => congrArg (fun (a : Local n) => a.opt.columns) (prior _ u.isLt)
  have hws : (fun u : Fin t => (d u).opt.value) = fun u : Fin t => (d' u).opt.value :=
    funext fun u => congrArg (fun (a : Local n) => a.opt.value) (prior _ u.isLt)
  change InverseMix.denseMix _ _ _ _ = InverseMix.denseMix _ _ _ _
  rw [hys,hws]

theorem continued_agreement {A A' : Matrix n} (tape : Tape n N k) (v δ : ℝ) (L t : ℕ)
    {B : Set (Fin n)} (hb : RowAgree A A' B) (he : Agree A A' (empiricalBatch tape t))
    (hm : Agree A A' (rows (highRows (localData A B tape v δ L t) v δ))) :
    RowAgree A A' (advance A B tape v δ L t) := by
  intro i hi j
  rcases hi with hi | h | h
  · exact hb i hi j
  · have hx := (ZeroError.empiricalMix (Nat.succ_pos k) (tape.dualRows t)).property.1 i
    have hn : ((ZeroError.empiricalMix (Nat.succ_pos k) (tape.dualRows t)).val i) ≠ 0 := h
    obtain ⟨u,hu⟩ := ZeroError.empirical_support (Nat.succ_pos k) (tape.dualRows t) (lt_of_le_of_ne hx (Ne.symm hn))
    apply he
    apply mem_union.mpr
    left
    exact mem_product.mpr ⟨mem_image.mpr ⟨u,mem_univ _,hu⟩,mem_univ _⟩
  · exact hm i j (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩)

theorem instrument_same {A A' : Matrix n} (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L K fuel t : ℕ)
    (hist : branchRows A initial tape v δ L t = branchRows A' initial tape v δ L t)
    (knownRows : RowAgree A A' (branchRows A initial tape v δ L t))
    (prior : ∀ u<t, atStep A initial tape v δ L u = atStep A' initial tape v δ L u)
    (obs : ReadAgree A A' (instrument A initial tape v δ L K fuel t).2) :
    instrument A initial tape v δ L K fuel t = instrument A' initial tape v δ L K fuel t := by
  induction fuel generalizing t with
  | zero =>
    let B := branchRows A initial tape v δ L t
    have eqf := known_feasible_eq v knownRows
    have eqr := RowSelector.rowPick_agrees (branchRows A initial tape v δ L t) v knownRows
    simp only [instrument,loop,← hist,eqf,eqr,colAnswer_eq initial tape v δ L t prior]
  | succ f ih =>
    let B := branchRows A initial tape v δ L t
    let d := atStep A initial tape v δ L t
    let d' := atStep A' initial tape v δ L t
    have eqf : RestrictedSolve.feasible A B v = RestrictedSolve.feasible A' B v := known_feasible_eq v knownRows
    by_cases hf : (RestrictedSolve.feasible A B v).Nonempty
    · have hf' : (RestrictedSolve.feasible A' B v).Nonempty := eqf ▸ hf
      dsimp only [B] at hf hf'
      have inc : coverBatch tape t ∈ (instrument A initial tape v δ L K (f+1) t).2 ∧
          empiricalBatch tape t ∈ (instrument A initial tape v δ L K (f+1) t).2 := by
        simp only [instrument,if_pos hf]
        split <;> simp
      have heq : d = d' := by
        change localData A B tape v δ L t = localData A' (branchRows A' initial tape v δ L t) tape v δ L t
        rw [←hist]
        exact local_read_eq tape v δ L t knownRows (obs _ inc.1) (obs _ inc.2)
      have heqm : highRows d v δ = highRows d' v δ := congrArg (fun s => highRows s v δ) heq
      by_cases hcap : (highRows (atStep A initial tape v δ L t) v δ).card ≤ K
      · have hm : rows (highRows d v δ) ∈ (instrument A initial tape v δ L K (f+1) t).2 := by
          simp [instrument,hf,hcap,d]
        have hnext : branchRows A initial tape v δ L (t+1) = branchRows A' initial tape v δ L (t+1) := by
          ext i
          change (i ∈ branchRows A initial tape v δ L t ∨ d.emp i ≠ 0 ∨ v+4*δ < d.est i) ↔
            i ∈ branchRows A' initial tape v δ L t ∨ d'.emp i ≠ 0 ∨ v+4*δ < d'.est i
          rw [hist,heq]
        have nextKnown := continued_agreement tape v δ L t knownRows (obs _ inc.2) (obs _ hm)
        have hp : ∀ u<t+1, atStep A initial tape v δ L u = atStep A' initial tape v δ L u := by
          intro u hu
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with h | rfl
          · exact prior u h
          · exact heq
        have ho : ReadAgree A A' (instrument A initial tape v δ L K f (t+1)).2 := by
          intro batch hb
          apply obs
          simp only [instrument,if_pos hf,if_pos hcap,List.mem_cons]
          exact Or.inr (Or.inr (Or.inr hb))
        have recEq := ih (t+1) hnext nextKnown hp ho
        have hcap' : (highRows (atStep A' initial tape v δ L t) v δ).card ≤ K := heqm ▸ hcap
        simp only [instrument,←hist,if_pos hf,if_pos hf',if_pos hcap,if_pos hcap',recEq]
        rw [show highRows (atStep A initial tape v δ L t) v δ = highRows (atStep A' initial tape v δ L t) v δ from heqm]
      · have hcap' : ¬ (highRows (atStep A' initial tape v δ L t) v δ).card ≤ K := heqm ▸ hcap
        simp only [instrument,←hist,if_pos hf,if_pos hf',if_neg hcap,if_neg hcap']
    · have hf' : ¬(RestrictedSolve.feasible A' B v).Nonempty := eqf ▸ hf
      have eqr := RowSelector.rowPick_agrees (branchRows A initial tape v δ L t) v knownRows
      dsimp only [B] at hf hf'
      simp only [instrument,←hist,if_neg hf,if_neg hf',eqr]

/-- From the actual initial survey onward, matching returned values imply the
same final row/column strategies, the same success/failure indication, and
the same actual list of all queried batches on both matrices. -/
theorem execute_same {A A' : Matrix n} {K : ℕ} (w : Fin K → Fin n) (tape : Tape n N k)
    (v δ : ℝ) (L T : ℕ)
    (obs : ReadAgree A A' (execute A w tape v δ L T).2) :
    execute A w tape v δ L T = execute A' w tape v δ L T := by
  let B := Paper01.InitialRows.initialSet K n w
  have known : RowAgree A A' B := by
    intro i hi j
    apply obs (rows (Paper01.InitialRows.readRows K n w)) (by change _ ∈ rows (Paper01.InitialRows.readRows K n w) :: _; exact List.mem_cons_self)
    exact mem_product.mpr ⟨hi,mem_univ _⟩
  have hs := instrument_same (A:=A) (A':=A') B tape v δ L K T 0 rfl known
    (fun _ h => (Nat.not_lt_zero _ h).elim) (fun b hb => obs b (List.mem_cons_of_mem _ hb))
  exact congrArg (fun z : Option (Reply n) × List (Batch n) => (z.1, rows (Paper01.InitialRows.readRows K n w) :: z.2)) hs

#print axioms center_opt_before_draws
#print axioms execute_same
end
end Paper01.Upper.DenseStageCausality
