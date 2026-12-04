import SingleLog.ScanWitness

/-! Replaying the actual cumulative scanner after shortening the initial
samples. Local computations may keep different internal weights for actions
absent from one run. Only their selected physical actions must agree. -/
namespace Paper01.SingleLog.ScanDeletion
open Finset RectangleRun CumulativeScan ScanWitness
variable {n T K m m' : ℕ} {W W' Y Y' : Type}

def choicesAgree (l : Moves n K W) (r : Moves n K W') : Prop :=
  l.row = r.row ∧ l.col = r.col

private theorem gains_agree {l : Moves n K W} {r : Moves n K W'} (h : choicesAgree l r)
    (A : Table n) : rowGain l A = rowGain r A ∧ colGain l A = colGain r A := by
  constructor <;> funext i
  · simp only [rowGain, baseline, h.1, h.2]
  · simp only [colGain, baseline, h.1, h.2]

variable (small : Local n T K m' W' Y') (big : Local n T K m W Y) (A : Table n)

def selectedAt (a : ℕ) := choicesAgree (small.selections A a) (big.selections A a)

def sameViol (a : ℕ) : Prop :=
  (small.algorithm.stage A a).rowViol = (big.algorithm.stage A a).rowViol ∧
  (small.algorithm.stage A a).colViol = (big.algorithm.stage A a).colViol

private theorem scores_agree (a : ℕ) (h : ∀ b<a, selectedAt small big A b) :
    (small.algorithm.stage A a).rowScore = (big.algorithm.stage A a).rowScore ∧
    (small.algorithm.stage A a).colScore = (big.algorithm.stage A a).colScore := by
  constructor <;> funext i q
  · rw [(small.stage_score A a i q).1, (big.stage_score A a i q).1]
    exact sum_congr rfl fun b hb => by rw [(gains_agree (h b (mem_range.mp hb)) A).1]
  · rw [(small.stage_score A a i q).2, (big.stage_score A a i q).2]
    exact sum_congr rfl fun b hb => by rw [(gains_agree (h b (mem_range.mp hb)) A).2]

/-- A single local replay premise: two stage selectors produce the same
physical actions when past choices and violations agree and all original
selected seed labels are still present. The induction below then preserves
both *actual* cumulative violation sets, including on duplicate samples. -/
def LocalReplay (t : ℕ) : Prop := ∀ a < t,
  (∀ b<a, selectedAt small big A b) → (∀ b≤a, sameViol small big A b) →
  (∀ z, (big.selections A a).row z ∈ support big.rowSample →
    (big.selections A a).row z ∈ support small.rowSample) →
  (∀ z, (big.selections A a).col z ∈ support big.colSample →
    (big.selections A a).col z ∈ support small.colSample) → selectedAt small big A a

theorem replay (t : ℕ) (localStep : LocalReplay small big A t)
    (rows : ∀ a < t, (∀ z, (big.selections A a).row z ∈ support big.rowSample →
        (big.selections A a).row z ∈ support small.rowSample) ∧
      strictViol (support small.rowSample) (big.algorithm.stage A (a+1)).rowScore =
        strictViol (support big.rowSample) (big.algorithm.stage A (a+1)).rowScore)
    (cols : ∀ a < t, (∀ z, (big.selections A a).col z ∈ support big.colSample →
        (big.selections A a).col z ∈ support small.colSample) ∧
      strictViol (support small.colSample) (big.algorithm.stage A (a+1)).colScore =
        strictViol (support big.colSample) (big.algorithm.stage A (a+1)).colScore) :
    (∀ b<t, selectedAt small big A b) ∧ sameViol small big A t := by
  have all : ∀ a ≤ t, (∀ b<a, selectedAt small big A b) ∧
      (∀ b≤a, sameViol small big A b) := by
    intro a
    induction a with
    | zero =>
      intro _
      exact ⟨fun _ h => by omega,fun b hb => by
        obtain rfl : b=0 := by omega
        exact ⟨rfl,rfl⟩⟩
    | succ a ih =>
      intro h
      obtain ⟨past,viol⟩ := ih (by omega)
      have ha : a<t := by omega
      have win := localStep a ha past viol (rows a ha).1 (cols a ha).1
      have nextPast : ∀ b<a+1, selectedAt small big A b := by
        intro b hb
        by_cases eq : b=a
        · exact eq ▸ win
        · exact past b (by omega)
      obtain ⟨rs,cs⟩ := scores_agree small big A (a+1) nextPast
      refine ⟨nextPast, ?_⟩
      intro b hb
      by_cases prev : b≤a
      · exact viol b prev
      obtain rfl : b=a+1 := by omega
      constructor
      · change (small.algorithm.stage A a).rowViol ∪
            strictViol (support small.rowSample) (small.algorithm.stage A (a+1)).rowScore =
          (big.algorithm.stage A a).rowViol ∪
            strictViol (support big.rowSample) (big.algorithm.stage A (a+1)).rowScore
        rw [(viol a le_rfl).1,rs,(rows a ha).2]
      · change (small.algorithm.stage A a).colViol ∪
            strictViol (support small.colSample) (small.algorithm.stage A (a+1)).colScore =
          (big.algorithm.stage A a).colViol ∪
            strictViol (support big.colSample) (big.algorithm.stage A (a+1)).colScore
        rw [(viol a le_rfl).2,cs,(cols a ha).2]
  exact ⟨(all t le_rfl).1,(all t le_rfl).2 t le_rfl⟩

/-- Explicit simultaneous compression witnesses for both sides of the big
run. For deleting just one side the other initial sample is kept whole. -/
theorem certificates [NeZero m] [NeZero T] (t : ℕ) :
    ∃ Pr Pc : Finset (Fin m), Pr.card ≤ t*(K+1) ∧ Pc.card ≤ t*(K+1) ∧
    ∀ (R C : Finset (Fin m)), Pr ⊆ R → Pc ⊆ C →
    ∀ (small : Local n T K m' W' Y'), support small.rowSample = R.image big.rowSample →
      support small.colSample = C.image big.colSample → LocalReplay small big A t →
      (∀ b<t, selectedAt small big A b) ∧ sameViol small big A t := by
  obtain ⟨Pr,_,rc,hr⟩ := protect_run t univ big.rowSample univ_nonempty
    (fun a => (big.selections A a).row) (fun a => (big.algorithm.stage A (a+1)).rowScore)
  obtain ⟨Pc,_,cc,hc⟩ := protect_run t univ big.colSample univ_nonempty
    (fun a => (big.selections A a).col) (fun a => (big.algorithm.stage A (a+1)).colScore)
  refine ⟨Pr,Pc,rc,cc,?_⟩
  intro R C r c small hR hC localStep
  apply replay small big A t localStep
  · intro a ha
    rw [hR]
    exact hr R r (subset_univ _) ⟨a,ha⟩
  · intro a ha
    rw [hC]
    exact hc C c (subset_univ _) ⟨a,ha⟩

#print axioms certificates
end Paper01.SingleLog.ScanDeletion
