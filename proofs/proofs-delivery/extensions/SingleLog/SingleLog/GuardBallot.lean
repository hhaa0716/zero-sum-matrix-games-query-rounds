import SingleLog.ScannerSpecialists
import SingleLog.FallbackPair

/-! A correcting action pair selected in the current rectangle is a genuine
possible pair of winners of the original finite ballot mechanism. -/
namespace Paper01.SingleLog.GuardBallot
open Finset PermutationSampler PermTicketLaw GroupedTickets RoundedTrajectory
open scoped Classical BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] {H M : ℕ}

private theorem profile_reaches {b : ℕ} (c : Profile I b) {i : I} (h : 0<c.copies i) :
    ∃ p : Ballot I b, c.pick p = i := by
  classical
  let z : I × Fin b := (i,⟨0,h.trans_le (c.bounded i)⟩)
  have hz : z ∈ offered b c.copies := mem_offered.mpr h
  let S := offered b c.copies
  have hn : S.Nonempty := ⟨z,hz⟩
  let base := Equiv.refl (I × Fin b)
  let v : I × Fin b := first S hn base
  let p := Equiv.swap z v
  have minimal (x : S) : rank p z ≤ rank p x := by
    have hin : p x ∈ S := by
      unfold p
      rw [Equiv.swap_apply_def]
      split
      · exact (first S hn base).property
      · split
        · exact hz
        · exact x.property
    have least := first_le S hn base ⟨_,hin⟩
    simpa [p, v, rank, base] using least
  refine ⟨p, ?_⟩
  have win : first S hn p = ⟨z,hz⟩ := first_eq_of_le _ _ _ _ minimal
  exact congrArg (fun a : ↥S => a.val.1) win

theorem choose_reaches (hH : 2^M≤H) (s : Finset I) (hs : s.Nonempty) (w : I → ℝ)
    (validWeights : ∀ i∈s, inRange M (w i)) (i : I) (hi : i ∈ s) :
    ∃ p : Ballot I (H*2^M), choose hH s hs w p = i := by
  obtain ⟨bound,existsPos⟩ := FloorExpectation.ballot_counts s w hs hH validWeights
  let c := floorProfile s H w bound existsPos
  have h : 0 < c.copies i := by
    change 0 < floorCount s H w i
    simp only [floorCount, if_pos hi]
    apply Nat.floor_pos.mpr
    have wpos : 0 ≤ w i := (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^M).trans (validWeights i hi).1
    have q := (div_le_iff₀ (by positivity : (0:ℝ)<2^M)).mp (validWeights i hi).1
    have sh : (2:ℝ)^M ≤ H := by exact_mod_cast hH
    exact q.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right sh wpos)
  obtain ⟨p,hp⟩ := profile_reaches c h
  exact ⟨p,by simpa only [RoundedTrajectory.choose, dif_pos validWeights] using hp⟩

private theorem updated_total (a : Finset I) (w f : I → ℝ) (η : ℝ) (i : I) :
    (∑ j, updated a w f η i j) = (∑ j ∈ univ \ a, w j) +
      (∑ j ∈ a, w j * (1+η*(f j-f i))) := by
  rw [← sum_sdiff a.subset_univ]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun j hj => by simp [updated,(mem_sdiff.mp hj).2]
  · exact sum_congr rfl fun j hj => by simp [updated,hj]

/-- With one safe permutation pair in the same finite tape alphabet, every
reachable microstep has a correction which does not increase total wealth. -/
theorem exists_safe (hH : 2^M≤H) (C : Controller I X) (t : ℕ) (s : State I X)
    (η : ℝ) (hη : 0≤η) (validWeights : valid M s) :
    ∃ p : Pair I H M, total (step hH C η t s p) ≤ total s := by
  let r := C.rows t s
  let c := C.cols t s
  let A := C.payoff t s
  let sleepr := ∑ i ∈ univ \ r, s.row i
  let sleepc := ∑ j ∈ univ \ c, s.col j
  have pos : (0:ℝ)<1/(2:ℝ)^M := by positivity
  obtain ⟨i,hi,j,hj,safe⟩ := FallbackPair.exists_nonincreasing_pair r c s.row s.col A η
    (sleepr+sleepc) (C.rows_ne t s) (C.cols_ne t s) hη
    (fun a _ => pos.trans_le (validWeights.1 a).1) (fun a _ => pos.trans_le (validWeights.2 a).1)
  obtain ⟨p,hp⟩ := choose_reaches hH r (C.rows_ne t s) s.row (fun a _ => validWeights.1 a) i hi
  obtain ⟨q,hq⟩ := choose_reaches hH c (C.cols_ne t s) s.col (fun a _ => validWeights.2 a) j hj
  refine ⟨(p,q),?_⟩
  have fullr : sleepr + ∑ a ∈ r, s.row a = ∑ a, s.row a := sum_sdiff r.subset_univ
  have fullc : sleepc + ∑ a ∈ c, s.col a = ∑ a, s.col a := sum_sdiff c.subset_univ
  unfold total step
  change (∑ k, updated r s.row (fun a => A a (choose hH c _ s.col q)) η (choose hH r _ s.row p) k) +
      (∑ k, updated c s.col (fun b => 1-A (choose hH r _ s.row p) b) η (choose hH c _ s.col q) k)
      ≤ (∑ a, s.row a)+(∑ a, s.col a)
  rw [hp,hq,updated_total,updated_total]
  simp only [sub_sub_sub_cancel_left]
  change (sleepr + _) + (sleepc + _) ≤ _
  linarith only [safe,fullr,fullc]

#print axioms choose_reaches
#print axioms exists_safe
end
end Paper01.SingleLog.GuardBallot
