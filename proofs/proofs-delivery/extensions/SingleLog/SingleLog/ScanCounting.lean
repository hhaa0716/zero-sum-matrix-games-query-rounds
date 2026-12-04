import SingleLog.ScanDeletion
import SingleLog.PairCover

/-! Leave-two-out counting on the actual cumulative scans. The two runs
may share a fixed opponent sample and all their private ballots. -/
namespace Paper01.SingleLog.ScanCounting
open Finset RectangleRun CumulativeScan ScanWitness ScanDeletion
variable {n T K m : ℕ} {W Y I : Type} [DecidableEq I] [NeZero T]

variable (F : Finset I → Local n T K m W Y) (A : Table n) (t : ℕ)

def sampled (row : Bool) (U : Finset I) :=
  if row then support (F U).rowSample else support (F U).colSample

def decisions (row : Bool) (U : Finset I) (a : Fin t) : Fin K → Fin n :=
  if row then ((F U).selections A a).row else ((F U).selections A a).col

def scoreAfter (row : Bool) (U : Finset I) (a : Fin t) : Fin n → Fin T → ℚ :=
  if row then ((F U).algorithm.stage A (a+1)).rowScore
  else ((F U).algorithm.stage A (a+1)).colScore

def violations (row : Bool) (U : Finset I) :=
  if row then ((F U).algorithm.stage A t).rowViol else ((F U).algorithm.stage A t).colViol

theorem actual_pair_count (row : Bool) (slots : Finset I) (label : I → Fin n)
    (seed : ∀ U ⊆ slots, U.Nonempty → sampled F row U = U.image label)
    (other : ∀ U ⊆ slots, ∀ V ⊆ U, V.Nonempty → sampled F (!row) U = sampled F (!row) V)
    (step : ∀ U ⊆ slots, ∀ V ⊆ U, V.Nonempty → LocalReplay (F V) (F U) A t)
    (hrest : ∀ i ∈ slots, ∀ j ∈ slots, i ≠ j → ((slots.erase i).erase j).Nonempty) :
    ((slots ×ˢ slots).filter (fun p => p.1 ≠ p.2 ∧
      label p.1 ∈ violations F A t row ((slots.erase p.1).erase p.2) ∧
      label p.2 ∈ violations F A t row ((slots.erase p.1).erase p.2))).card ≤
        2*(t*(K+1))^2 := by
  classical
  let need (U : Finset I) (hu : U.Nonempty) := protect_run t U label hu
    (decisions F A t row U) (scoreAfter F A t row U)
  let pr (U : Finset I) := if hu : U.Nonempty then (need U hu).choose else ∅
  apply PairCover.stable_double_violations slots label (violations F A t row) pr
  · intro U _
    by_cases hu : U.Nonempty
    · simpa only [pr, dif_pos hu] using (need U hu).choose_spec.2.1
    · simp [pr, hu]
  · intro U _
    by_cases hu : U.Nonempty
    · simpa only [pr, dif_pos hu] using (need U hu).choose_spec.1
    · simp [pr, hu]
  · intro U hU i hi
    have hseed : label i ∈ sampled F row U := (seed U hU ⟨i,hi⟩) ▸ mem_image_of_mem label hi
    cases row with
    | false => exact disjoint_left.mp ((F U).excluded A t).2 hseed
    | true => exact disjoint_left.mp ((F U).excluded A t).1 hseed
  · intro U hU V hV vn keep
    have un := vn.mono hV
    have keptLabels (a : Fin t) := (need U un).choose_spec.2.2 V
      (by simpa only [pr, dif_pos un] using keep) hV a
    have equalOther := other U hU V hV vn
    have big := seed U hU un
    have small := seed V (hV.trans hU) vn
    have localStep := step U hU V hV vn
    cases row with
    | true =>
      change support (F U).colSample = support (F V).colSample at equalOther
      have rr (a : ℕ) (ha : a<t) := keptLabels ⟨a,ha⟩
      refine (replay (F V) (F U) A t localStep ?_ ?_).2.1
      · intro a ha
        change support (F U).rowSample = _ at big
        change support (F V).rowSample = _ at small
        rw [small,big]
        exact rr a ha
      · intro a ha
        rw [equalOther]
        exact ⟨fun _ h => h, rfl⟩
    | false =>
      change support (F U).rowSample = support (F V).rowSample at equalOther
      refine (replay (F V) (F U) A t localStep ?_ ?_).2.2
      · intro a ha
        rw [equalOther]
        exact ⟨fun _ h => h, rfl⟩
      · intro a ha
        change support (F U).colSample = _ at big
        change support (F V).colSample = _ at small
        rw [small,big]
        exact keptLabels ⟨a,ha⟩
  · exact hrest

#print axioms actual_pair_count
end Paper01.SingleLog.ScanCounting
