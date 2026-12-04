import SingleLog.ScannerSeedSets
import SingleLog.ScannerDeletion
import SingleLog.ScanCounting

/-! The leave-two-out bound for the actual bounded rational entry scanner.
The set-valued learner below depends on the training labels only. Fixing the
board, the opponent sample and the complete ballot tape has no effect on
the statements. -/
namespace Paper01.SingleLog.ScannerSampleCounting
open Finset RectangleRun CumulativeScan ScannerSpecialists ScannerDeletion ScannerSeedSets
open scoped Classical
noncomputable section
variable {n T K H M : ℕ}

def seeds (hn : 0<n) (row : Bool) (other train : Finset (Fin n)) : Seeds n where
  size := n
  pos := hn
  rows := present ⟨0,hn⟩ (if row then train else other)
  cols := present ⟨0,hn⟩ (if row then other else train)

def learner (P : Setting n T K H M) (hn : 0<n) (row : Bool)
    (other : Finset (Fin n)) (A : Table n) (t : ℕ) (train : Finset (Fin n)) : Finset (Fin n) :=
  let s := P.state (seeds hn row other train) A t
  if row then s.rowViol else s.colViol

/-- Nonempty sampled seeds may be padded or deduplicated when evaluating
the learner. In particular this gives the original, unpadded, actual run
with its per-side m independent uniform slots. -/
theorem learner_actual (P : Setting n T K H M) (hn : 0<n) (row : Bool)
    (S : Seeds n) (A : Table n) (t : ℕ) :
    learner P hn row (if row then support S.cols else support S.rows) A t
      (if row then support S.rows else support S.cols) =
        if row then (P.state S A t).rowViol else (P.state S A t).colViol := by
  let U := seeds hn row (if row then support S.cols else support S.rows)
    (if row then support S.rows else support S.cols)
  have hne (x : Fin S.size → Fin n) : (support x).Nonempty := by
    exact ⟨x ⟨0,S.pos⟩,mem_image.mpr ⟨⟨0,S.pos⟩,mem_univ _,rfl⟩⟩
  have rr : support U.rows = support S.rows := by
    cases row <;> simp [U,seeds,support_present _ _ (hne _)]
  have cc : support U.cols = support S.cols := by
    cases row <;> simp [U,seeds,support_present _ _ (hne _)]
  have eq : (P.machine U).algorithm = (P.machine S).algorithm :=
    same_queries _ _ _ _ U.pos S.pos P.stages P.capacity P.rate P.ballots rr cc
  change (if row then ((P.machine U).algorithm.stage A t).rowViol
    else ((P.machine U).algorithm.stage A t).colViol) = _
  rw [eq]
  rfl

theorem pair_count {I : Type} [DecidableEq I] (P : Setting n T K H M) (hn : 0<n)
    (row : Bool) (other : Finset (Fin n)) (A : Table n) (t : ℕ)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (horizon : t*K≤M)
    (slots : Finset I) (label : I → Fin n)
    (hrest : ∀ i ∈ slots, ∀ j ∈ slots, i ≠ j → ((slots.erase i).erase j).Nonempty) :
    ((slots ×ˢ slots).filter (fun p => p.1 ≠ p.2 ∧
      label p.1 ∈ learner P hn row other A t (((slots.erase p.1).erase p.2).image label) ∧
      label p.2 ∈ learner P hn row other A t (((slots.erase p.1).erase p.2).image label))).card ≤
        2*(t*(K+1))^2 := by
  let _ : NeZero T := ⟨by have := P.stages; omega⟩
  let seed (U : Finset I) := seeds hn row other (U.image label)
  let F (U : Finset I) := P.machine (seed U)
  apply ScanCounting.actual_pair_count F A t row slots label
  · intro U _ hU
    cases row <;> exact support_present _ _ (hU.image _)
  · intro U _ V _ _
    cases row <;> rfl
  · intro U _ V sub hv
    have hu := hv.mono sub
    apply P.local_replay (seed V) (seed U) A t hη horizon
    · cases row
      · exact Subset.rfl
      · change support (present _ (V.image label)) ⊆ support (present _ (U.image label))
        rw [support_present _ _ (hv.image _),support_present _ _ (hu.image _)]
        exact image_subset_image sub
    · cases row
      · change support (present _ (V.image label)) ⊆ support (present _ (U.image label))
        rw [support_present _ _ (hv.image _),support_present _ _ (hu.image _)]
        exact image_subset_image sub
      · exact Subset.rfl
  · exact hrest

#print axioms pair_count
end
end Paper01.SingleLog.ScannerSampleCounting
