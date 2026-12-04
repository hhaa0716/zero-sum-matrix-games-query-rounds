import DensePairStep

/-! Two dense sampling tapes may differ after an early exit. Only slots used
on the observed branch constrain its future queries and its returned answer. -/
namespace Paper01.Upper.DensePairCausal

open Finset DenseStage DenseStageAnswer DenseBasicTrace DenseStageCausality
open scoped Classical
noncomputable section

variable {n N k : ℕ} {A A' : Matrix n}

abbrev Outcome (n : ℕ) := Option (Reply n) × List (Batch n)

structure Coupled (A A' : Matrix n) (x y : Outcome n) : Prop where
  next : ∀ p : ℕ, ReadAgree A A' (x.2.take p) → x.2.take (p+1) = y.2.take (p+1)
  all : ReadAgree A A' x.2 → x = y

def prepend (b : Batch n) (x : Outcome n) : Outcome n := (x.1,b :: x.2)

theorem coupled_refl (x : Outcome n) : Coupled A A' x x :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- A common new batch can be issued without its answers. The remainder
only has to be coupled if the two matrices respond identically to it. -/
theorem cons_coupled (b : Batch n) (x y : Outcome n)
    (h : Agree A A' b → Coupled A A' x y) : Coupled A A' (prepend b x) (prepend b y) := by
  constructor
  · intro p hp
    cases p with
    | zero => rfl
    | succ p =>
      have obs : ReadAgree A A' (b :: x.2.take p) := hp
      have hh := (h (obs _ List.mem_cons_self)).next p
        (fun b' hm => obs b' (List.mem_cons_of_mem _ hm))
      exact congrArg (b :: ·) hh
  · intro obs
    have hh := (h (obs _ List.mem_cons_self)).all
      (fun b' hm => obs b' (List.mem_cons_of_mem _ hm))
    rw [hh]

private def afterEmpirical (A : Matrix n) (initial : Set (Fin n)) (h : Tape n N k)
    (v δ : ℝ) (L K f t : ℕ) : Outcome n :=
  let m := highRows (atStep A initial h v δ L t) v δ
  if m.card ≤ K then prepend (rows m) (instrument A initial h v δ L K f (t+1)) else (none,[])

private theorem live (A : Matrix n) (initial : Set (Fin n)) (h : Tape n N k)
    (v δ : ℝ) (L K f t : ℕ)
    (hf : (RestrictedSolve.feasible A (branchRows A initial h v δ L t) v).Nonempty) :
    instrument A initial h v δ L K (f+1) t = prepend (coverBatch h t)
      (prepend (empiricalBatch h t) (afterEmpirical A initial h v δ L K f t)) := by
  simp only [instrument, if_pos hf, afterEmpirical]
  split <;> rfl

/-- For any two tapes satisfying their common-seed sampling laws, every
next batch agrees after the actual earlier batches agree. Complete agreement
also forces identical outputs, including failure and early row certificates. -/
theorem instrument_coupled (initial : Set (Fin n)) (h h' : Tape n N k)
    (v δ : ℝ) (L K T fuel t : ℕ) (law : DensePairStep.Laws A A' initial h h' v δ L T)
    (bound : t+fuel ≤ T)
    (hist : branchRows A initial h v δ L t = branchRows A' initial h' v δ L t)
    (knownRows : RowAgree A A' (branchRows A initial h v δ L t))
    (prior : ∀ u<t, atStep A initial h v δ L u = atStep A' initial h' v δ L u) :
    Coupled A A' (instrument A initial h v δ L K fuel t)
                 (instrument A' initial h' v δ L K fuel t) := by
  induction fuel generalizing t with
  | zero =>
    have eqf := known_feasible_eq v knownRows
    have eqr := RowSelector.rowPick_agrees (branchRows A initial h v δ L t) v knownRows
    have hcol := DensePairStep.colAnswer_eq initial h h' v δ L t prior
    simp only [instrument,loop,← hist,eqf,eqr,hcol]
    exact coupled_refl _
  | succ f ih =>
    let B := branchRows A initial h v δ L t
    let d := atStep A initial h v δ L t
    let d' := atStep A' initial h' v δ L t
    have eqf := known_feasible_eq v knownRows
    by_cases hf : (RestrictedSolve.feasible A (branchRows A initial h v δ L t) v).Nonempty
    · have hf' : (RestrictedSolve.feasible A' (branchRows A' initial h' v δ L t) v).Nonempty := by
        rw [←hist,←eqf]; exact hf
      rw [live _ _ _ _ _ _ _ _ _ hf,live _ _ _ _ _ _ _ _ _ hf']
      obtain ⟨hc,more⟩ := law t (by omega) hist knownRows
      have cov := DensePairStep.cover_eq h h' t hc
      rw [←cov]
      apply cons_coupled
      intro readCover
      obtain ⟨hr,he⟩ := more readCover
      have emp := DensePairStep.empirical_eq h h' t hr he
      rw [←emp]
      apply cons_coupled
      intro readEmp
      have stepEq : d = d' := by
        change localData A B h v δ L t = localData A' (branchRows A' initial h' v δ L t) h' v δ L t
        rw [←hist]
        exact DensePairStep.local_eq h h' v δ L t knownRows hc hr he readCover readEmp
      have marks : highRows (atStep A initial h v δ L t) v δ =
          highRows (atStep A' initial h' v δ L t) v δ := congrArg (fun s => highRows s v δ) stepEq
      simp only [afterEmpirical,←marks]
      split
      · apply cons_coupled
        intro readMarks
        have hnext : branchRows A initial h v δ L (t+1) = branchRows A' initial h' v δ L (t+1) := by
          ext i
          change (i ∈ branchRows A initial h v δ L t ∨ d.emp i ≠ 0 ∨ v+4*δ < d.est i) ↔
            i ∈ branchRows A' initial h' v δ L t ∨ d'.emp i ≠ 0 ∨ v+4*δ < d'.est i
          rw [hist,stepEq]
        apply ih (t+1) (by omega) hnext
        · exact continued_agreement h v δ L t knownRows readEmp readMarks
        · intro u hu
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hp | rfl
          · exact prior u hp
          · exact stepEq
      · exact coupled_refl _
    · have hf' : ¬ (RestrictedSolve.feasible A' (branchRows A' initial h' v δ L t) v).Nonempty := by
        rw [←hist,←eqf]; exact hf
      have eqr := RowSelector.rowPick_agrees (branchRows A initial h v δ L t) v knownRows
      simp only [instrument,if_neg hf,if_neg hf']
      rw [←hist,eqr]
      exact coupled_refl _

#print axioms instrument_coupled
end
end Paper01.Upper.DensePairCausal
