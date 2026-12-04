import SingleLog.PermTicketLaw
import SingleLog.GroupedTickets

/-! An input-independent pair of ticket permutations, used at a step whose
two multiplicity profiles may depend on the entire current state. -/
namespace Paper01.SingleLog.PermutationSampler
open Finset
open MeasureTheory
open scoped BigOperators
open PrivateTape GroupedTickets PermTicketLaw
noncomputable section

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I] {b : ℕ}

/-- The ticket universe is fixed. Only the prefix offered by each label varies. -/
structure Profile (I : Type u) (b : ℕ) where
  copies : I → ℕ
  bounded : ∀ i, copies i ≤ b
  positive : ∃ i, 0 < copies i

abbrev Ballot (I : Type u) (b : ℕ) := Equiv.Perm (I × Fin b)

def Profile.pick (c : Profile I b) (p : Ballot I b) : I :=
  (first (offered b c.copies) (offered_nonempty c.bounded c.positive) p).val.1

def Profile.mean (c : Profile I b) (f : I → ℝ) : ℝ :=
  (∑ i, (c.copies i : ℝ) * f i) / ∑ i, (c.copies i : ℝ)

theorem Profile.pick_mean (c : Profile I b) (f : I → ℝ) :
    uniform (fun p => f (c.pick p)) = c.mean f :=
  (first_uniform (offered b c.copies) (offered_nonempty c.bounded c.positive)
    (fun z => f z.val.1)).trans (grouped_mean _ _ c.bounded f)

omit [DecidableEq I] in
/-- Thinning the other labels' ticket prefixes cannot change the selected
label if the original winner retains its prefix. The permutation is fixed. -/
theorem pick_after_deletion (old new : Profile I b) (p : Ballot I b)
    (thin : ∀ i, new.copies i ≤ old.copies i)
    (keep : old.copies (old.pick p) ≤ new.copies (old.pick p)) :
    new.pick p = old.pick p := by
  let win := first (offered b old.copies) (offered_nonempty old.bounded old.positive) p
  have hwin := mem_offered.mp win.property
  have hw : win.val ∈ offered b new.copies := mem_offered.mpr (hwin.trans_le keep)
  have hsub : offered b new.copies ⊆ offered b old.copies :=
    fun z hz => mem_offered.mpr ((mem_offered.mp hz).trans_le (thin z.1))
  exact congrArg Prod.fst (first_subset _ _ _ (offered_nonempty new.bounded new.positive) p hsub hw)

def floorProfile (active : Finset I) (scale : ℕ) (w : I → ℝ)
    (bound : ∀ i ∈ active, ⌊(scale:ℝ) * w i⌋₊ ≤ b)
    (positive : ∃ i ∈ active, 0 < ⌊(scale:ℝ) * w i⌋₊) : Profile I b where
  copies := floorCount active scale w
  bounded i := by
    classical
    by_cases hi : i ∈ active <;> simp [floorCount, hi, bound]
  positive := by
    classical
    obtain ⟨i, hi, hw⟩ := positive
    exact ⟨i, by simpa [floorCount, hi] using hw⟩

theorem floor_pick_mean (active : Finset I) (scale : ℕ) (w f : I → ℝ)
    (bound : ∀ i ∈ active, ⌊(scale:ℝ) * w i⌋₊ ≤ b)
    (positive : ∃ i ∈ active, 0 < ⌊(scale:ℝ) * w i⌋₊) :
    uniform (fun p => f ((floorProfile active scale w bound positive).pick p)) =
      (∑ i ∈ active, (⌊(scale:ℝ) * w i⌋₊ : ℝ) * f i) /
        (∑ i ∈ active, (⌊(scale:ℝ) * w i⌋₊ : ℝ)) := by
  unfold Profile.pick
  exact (first_uniform (offered b (floorCount active scale w)) _ (fun z => f z.val.1)).trans
    (floor_mean active scale b w f bound)

theorem pair_mean (r c : Profile I b) (f : I → I → ℝ) :
    uniform (fun p : Ballot I b × Ballot I b => f (r.pick p.1) (c.pick p.2)) =
      r.mean (fun i => c.mean (f i)) := by
  rw [uniform_prod]
  simp_rw [Profile.pick_mean c]
  exact r.pick_mean (fun i => c.mean (f i))

variable {S : Type v}

/-- Each ballot pair is drawn before querying the unknown matrix. The current
state can record as much of the previous transcript as the rule needs. -/
def ballotStep (profile : ℕ → S → Profile I b × Profile I b)
    (next : ℕ → S → I → I → S) (t : ℕ) (s : S) (p : Ballot I b × Ballot I b) : S :=
  next t s ((profile t s).1.pick p.1) ((profile t s).2.pick p.2)

def weightedIterate (profile : ℕ → S → Profile I b × Profile I b)
    (next : ℕ → S → I → I → S) (test : S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, s => test s
  | k+1, t, s =>
    (profile t s).1.mean (fun i => (profile t s).2.mean (fun j =>
      weightedIterate profile next test k (t+1) (next t s i j)))

theorem adaptive_replay (profile : ℕ → S → Profile I b × Profile I b)
    (next : ℕ → S → I → I → S) (test : S → ℝ) (k t : ℕ) (s : S) :
    uniform (fun p : Tape (Ballot I b × Ballot I b) k =>
      test (replay (ballotStep profile next) k t s p)) =
        weightedIterate profile next test k t s := by
  rw [replay_eq_iterate]
  induction k generalizing t s with
  | zero => rfl
  | succ k ih =>
    simp only [iterate, weightedIterate, ih, ballotStep]
    exact pair_mean (profile t s).1 (profile t s).2
      (fun i j => weightedIterate profile next test k (t+1) (next t s i j))

theorem adaptive_replay_integral (profile : ℕ → S → Profile I b × Profile I b)
    (next : ℕ → S → I → I → S) (test : S → ℝ) (k t : ℕ) (s : S)
    [MeasurableSpace (Tape (Ballot I b × Ballot I b) k)]
    [MeasurableSingletonClass (Tape (Ballot I b × Ballot I b) k)] :
    (∫ p, test (replay (ballotStep profile next) k t s p)
      ∂(PMF.uniformOfFintype (Tape (Ballot I b × Ballot I b) k)).toMeasure) =
      weightedIterate profile next test k t s := by
  rw [uniform_integral, adaptive_replay]

#print axioms floor_pick_mean
#print axioms adaptive_replay
#print axioms pick_after_deletion
end
end Paper01.SingleLog.PermutationSampler
