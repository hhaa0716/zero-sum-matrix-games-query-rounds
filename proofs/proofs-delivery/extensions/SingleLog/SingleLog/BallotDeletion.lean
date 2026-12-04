import SingleLog.RoundedTrajectory

/-! Pathwise deletion stability of the raw rounded specialist update. All
comparisons use the same fixed pair of ballots on the same ticket universe. -/
namespace Paper01.SingleLog.BallotDeletion
open Finset RoundedTrajectory PermutationSampler GroupedTickets FloorExpectation
open scoped Classical BigOperators
noncomputable section
variable {I X Y : Type*} [Fintype I] [DecidableEq I] {M H : ℕ}

/-- Removing active copies while retaining the old winner and its weight
preserves the chosen copy, irrespective of weights outside the smaller set. -/
theorem choose_after_deletion (hH : 2^M ≤ H) (a b : Finset I) (ha : a.Nonempty) (hb : b.Nonempty)
    (wSmall wBig : I → ℝ) (p : Ballot I (H*2^M)) (sub : a ⊆ b)
    (same : ∀ i ∈ a, wSmall i = wBig i)
    (rangeSmall : ∀ i ∈ a, inRange M (wSmall i)) (rangeBig : ∀ i ∈ b, inRange M (wBig i))
    (keep : choose hH b hb wBig p ∈ a) :
    choose hH a ha wSmall p = choose hH b hb wBig p := by
  let small := floorProfile a H wSmall (ballot_counts a wSmall ha hH rangeSmall).1
    (ballot_counts a wSmall ha hH rangeSmall).2
  let big := floorProfile b H wBig (ballot_counts b wBig hb hH rangeBig).1
    (ballot_counts b wBig hb hH rangeBig).2
  have survivor (i : I) (hi : i ∈ a) : small.copies i = big.copies i := by
    change floorCount a H wSmall i = floorCount b H wBig i
    simp only [floorCount, if_pos hi, if_pos (sub hi), same i hi]
  have retained : big.pick p ∈ a := by simpa only [RoundedTrajectory.choose, dif_pos rangeBig] using keep
  simp only [RoundedTrajectory.choose, dif_pos rangeSmall, dif_pos rangeBig]
  apply pick_after_deletion big small p _ (survivor _ retained).ge
  intro i
  by_cases hi : i ∈ a
  · exact (survivor i hi).le
  · change floorCount a H wSmall i ≤ _
    simp [floorCount,hi]

omit [Fintype I] in
/-- On surviving copies an update uses the same relative gain; on a copy
asleep in both executions the two weights remain equal automatically. -/
theorem updated_agree (a b : Finset I) (wSmall wBig fSmall fBig : I → ℝ) (η : ℝ)
    (sel k : I) (weight : wSmall k = wBig k) (active : k ∈ a ↔ k ∈ b)
    (credit : k ∈ a → fSmall k - fSmall sel = fBig k - fBig sel) :
    updated a wSmall fSmall η sel k = updated b wBig fBig η sel k := by
  by_cases hk : k ∈ a
  · simp only [updated, if_pos hk, if_pos (active.mp hk), weight, credit hk]
  · simp only [updated, if_neg hk, if_neg (fun h => hk (active.mpr h)), weight]

/-- The two winning copies, as used by the actual raw step. -/
def winners (hH : 2^M ≤ H) (C : Controller I X) (t : ℕ) (s : State I X)
    (p : Pair I H M) : I × I :=
  (choose hH (C.rows t s) (C.rows_ne t s) s.row p.1,
   choose hH (C.cols t s) (C.cols_ne t s) s.col p.2)

/-- The controllers and their histories may differ after shortening the
sample. At one step it suffices for their payoff tables to agree on the
smaller rectangle, with identical activation on the tracked copies. -/
theorem step_after_deletion (hH : 2^M ≤ H) (C : Controller I X) (B : Controller I Y)
    (t : ℕ) (s : State I X) (u : State I Y) (p : Pair I H M) (η : ℝ)
    (r c : Finset I)
    (validS : valid M s) (validB : valid M u)
    (smallR : C.rows t s ⊆ r) (smallC : C.cols t s ⊆ c)
    (rows : ∀ i ∈ r, i ∈ C.rows t s ↔ i ∈ B.rows t u)
    (cols : ∀ j ∈ c, j ∈ C.cols t s ↔ j ∈ B.cols t u)
    (wr : ∀ i ∈ r, s.row i = u.row i) (wc : ∀ j ∈ c, s.col j = u.col j)
    (pay : ∀ i ∈ C.rows t s, ∀ j ∈ C.cols t s, C.payoff t s i j = B.payoff t u i j)
    (keepR : (winners hH B t u p).1 ∈ C.rows t s)
    (keepC : (winners hH B t u p).2 ∈ C.cols t s) :
    winners hH C t s p = winners hH B t u p ∧
      (∀ i ∈ r, (step hH C η t s p).row i = (step hH B η t u p).row i) ∧
      (∀ j ∈ c, (step hH C η t s p).col j = (step hH B η t u p).col j) := by
  have hr := choose_after_deletion hH _ _ (C.rows_ne t s) (B.rows_ne t u) s.row u.row p.1
    (fun i hi => (rows i (smallR hi)).mp hi) (fun i hi => wr i (smallR hi))
    (fun i _ => validS.1 i) (fun i _ => validB.1 i) keepR
  have hc := choose_after_deletion hH _ _ (C.cols_ne t s) (B.cols_ne t u) s.col u.col p.2
    (fun j hj => (cols j (smallC hj)).mp hj) (fun j hj => wc j (smallC hj))
    (fun j _ => validS.2 j) (fun j _ => validB.2 j) keepC
  refine ⟨Prod.ext hr hc, ?_, ?_⟩
  · intro i hi
    simp only [step, hr, hc]
    apply updated_agree _ _ _ _ _ _ _ _ _ (wr i hi) (rows i hi)
    intro active
    exact congrArg₂ (fun x y : ℝ => x-y) (pay _ active _ keepC) (pay _ keepR _ keepC)
  · intro j hj
    simp only [step, hr, hc]
    apply updated_agree _ _ _ _ _ _ _ _ _ (wc j hj) (cols j hj)
    intro active
    exact congrArg₂ (fun x y : ℝ => (1-x)-(1-y)) (pay _ keepR _ active) (pay _ keepR _ keepC)

#print axioms step_after_deletion
end
end Paper01.SingleLog.BallotDeletion

namespace Paper01.SingleLog.BallotPhase
open Finset PrivateTape RoundedTrajectory BallotDeletion
noncomputable section
variable {I X Y : Type*} [Fintype I] [DecidableEq I] {M H : ℕ}

/-- The domains and observed payoff table stay fixed during a stage. The
controller may still record and carry arbitrary history. -/
structure Frame (I : Type*) where
  rows : Finset I
  cols : Finset I
  rows_ne : rows.Nonempty
  cols_ne : cols.Nonempty
  payoff : I → I → ℝ
  unit_pay : ∀ i j, 0 ≤ payoff i j ∧ payoff i j ≤ 1

def Frame.controller (F : Frame I) (rec : ℕ → State I X → I → I → X) : Controller I X where
  rows := fun _ _ => F.rows
  cols := fun _ _ => F.cols
  rows_ne := fun _ _ => F.rows_ne
  cols_ne := fun _ _ => F.cols_ne
  payoff := fun _ _ => F.payoff
  unit_pay := fun _ _ => F.unit_pay
  record := rec

/-- Selected specialists in chronological order, using exactly the states
of the original finite-tape recursion. -/
def picks (hH : 2^M≤H) (C : Controller I X) (η : ℝ) :
    (k t : ℕ) → State I X → Tape (Pair I H M) k → Fin k → I × I
  | 0, _, _, _ => Fin.elim0
  | k+1, t, s, w => Fin.cases (winners hH C t s w.1)
    (picks hH C η k (t+1) (step hH C η t s w.1) w.2)

/-- Every winner has an active label, even for the fallback branch of
the total ticket selector. -/
theorem choose_mem (hH : 2^M≤H) (a : Finset I) (ne : a.Nonempty) (w : I→ℝ)
    (p : PermutationSampler.Ballot I (H*2^M)) : choose hH a ne w p ∈ a := by
  classical
  unfold RoundedTrajectory.choose
  split
  · rename_i ok
    let P := PermutationSampler.floorProfile a H w (FloorExpectation.ballot_counts a w ne hH ok).1
      (FloorExpectation.ballot_counts a w ne hH ok).2
    let ticket := PermTicketLaw.first (GroupedTickets.offered (H*2^M) P.copies)
      (GroupedTickets.offered_nonempty P.bounded P.positive) p
    change ticket.val.1 ∈ a
    have ht := GroupedTickets.mem_offered.mp ticket.property
    change ticket.val.2.val < GroupedTickets.floorCount a H w ticket.val.1 at ht
    by_contra h
    simp [GroupedTickets.floorCount, h] at ht
  · exact ne.choose_spec

theorem picks_active (hH : 2^M≤H) (F : Frame I) (rec : ℕ → State I X → I → I → X)
    (η : ℝ) (k t : ℕ) (s : State I X) (w : Tape (Pair I H M) k) (z : Fin k) :
    let p := picks hH (F.controller rec) η k t s w z
    p.1 ∈ F.rows ∧ p.2 ∈ F.cols := by
  induction k generalizing t s with
  | zero => exact z.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) z
    · exact ⟨choose_mem hH F.rows F.rows_ne s.row w.1.1, choose_mem hH F.cols F.cols_ne s.col w.1.2⟩
    · exact ih (t+1) (step hH (F.controller rec) η t s w.1) w.2 j

def CommonWeights (r c : Finset I) (s : State I X) (l : State I Y) : Prop :=
  (∀ i∈r, s.row i = l.row i) ∧ (∀ j∈c, s.col j = l.col j)

omit [Fintype I] [DecidableEq I] in
private theorem valid_later {s : State I X} {t : ℕ} (ht : t≤M) (hs : valid t s) : valid M s :=
  ⟨fun i => RawWeightBounds.weaken_range ht (hs.1 i),
   fun j => RawWeightBounds.weaken_range ht (hs.2 j)⟩

/-- At stage exit the carried weights have exactly the global microstep
index needed to start the next stage, including on raw crossing paths. -/
theorem replay_valid (hH : 2^M≤H) (C : Controller I X) (η : ℝ) (hη : 0≤η ∧ η≤1/2)
    (k t : ℕ) (s : State I X) (w : Tape (Pair I H M) k) (hs : valid t s) :
    valid (t+k) (replay (step hH C η) k t s w) := by
  induction k generalizing t s with
  | zero => exact hs
  | succ k ih =>
    have hw := ih (t+1) (step hH C η t s w.1) w.2 (step_valid _ _ hη _ _ _ hs)
    simpa only [replay, show t+1+k = t+(k+1) by omega] using hw

/-- On a fixed stage tape, retaining every actual winning specialist on both
sides preserves the entire sequence of selected pairs and every common
terminal weight (including those dormant in both rectangles). -/
theorem phase_replay (hH : 2^M≤H) (a b : Frame I)
    (ra : ℕ → State I X → I → I → X) (rb : ℕ → State I Y → I → I → Y)
    (r c : Finset I) (rsub : a.rows ⊆ r) (csub : a.cols ⊆ c)
    (rows : ∀ i∈r, i∈a.rows ↔ i∈b.rows) (cols : ∀ j∈c, j∈a.cols ↔ j∈b.cols)
    (credit : ∀ i∈a.rows, ∀ j∈a.cols, a.payoff i j = b.payoff i j)
    (η : ℝ) (hη : 0≤η ∧ η≤1/2) (k t : ℕ) (time : t+k≤M)
    (s : State I X) (l : State I Y) (hs : valid t s) (hl : valid t l)
    (eqw : CommonWeights r c s l) (w : Tape (Pair I H M) k)
    (keep : ∀ z, let p := picks hH (b.controller rb) η k t l w z
      p.1 ∈ a.rows ∧ p.2 ∈ a.cols) :
    picks hH (a.controller ra) η k t s w = picks hH (b.controller rb) η k t l w ∧
      CommonWeights r c (replay (step hH (a.controller ra) η) k t s w)
        (replay (step hH (b.controller rb) η) k t l w) := by
  induction k generalizing t s l with
  | zero => exact ⟨rfl,eqw⟩
  | succ k ih =>
    have head := keep 0
    obtain ⟨win,wr,wc⟩ := step_after_deletion hH (a.controller ra) (b.controller rb)
      t s l w.1 η r c (valid_later (by omega) hs) (valid_later (by omega) hl) rsub csub
      rows cols eqw.1 eqw.2 credit head.1 head.2
    obtain ⟨tail, final⟩ := ih (t+1) (by omega) (step hH (a.controller ra) η t s w.1)
      (step hH (b.controller rb) η t l w.1) (step_valid _ _ hη _ _ _ hs)
      (step_valid _ _ hη _ _ _ hl) ⟨wr,wc⟩ w.2 (fun z => keep z.succ)
    refine ⟨?_,final⟩
    funext z
    refine Fin.cases ?_ (fun j => ?_) z
    · exact win
    · exact congrFun tail j

#print axioms phase_replay
#print axioms picks_active

private theorem other_stages {T : ℕ} (hT : 1<T) (q : Fin T) :
    (univ.erase q).Nonempty := by
  apply card_pos.mp
  simp only [card_erase_of_mem (mem_univ q), card_univ, Fintype.card_fin]
  omega

/-- At stage q, every retained physical action has one awake specialist for
each omitted stage other than q. The payoff projects both copies to actions. -/
def Frame.specialists {n T : ℕ} (F : Frame (Fin n)) (q : Fin T) (hT : 1<T) :
    Frame (Fin n × Fin T) where
  rows := F.rows ×ˢ univ.erase q
  cols := F.cols ×ˢ univ.erase q
  rows_ne := F.rows_ne.product (other_stages hT q)
  cols_ne := F.cols_ne.product (other_stages hT q)
  payoff := fun i j => F.payoff i.1 j.1
  unit_pay := fun i j => F.unit_pay i.1 j.1

/-- For the omitted-stage specialists of the cumulative scanner, protecting
the winning physical labels suffices. Every common physical label retains
all of its final copy weights, including the copy asleep at this stage. -/
theorem physical_phase_replay {n T : ℕ} (hH : 2^M≤H) (q : Fin T) (hT : 1<T)
    (a b : Frame (Fin n))
    (ra : ℕ → State (Fin n × Fin T) X → (Fin n × Fin T) → (Fin n × Fin T) → X)
    (rb : ℕ → State (Fin n × Fin T) Y → (Fin n × Fin T) → (Fin n × Fin T) → Y)
    (r c : Finset (Fin n)) (rsub : a.rows ⊆ r) (csub : a.cols ⊆ c)
    (rows : ∀ i∈r, i∈a.rows ↔ i∈b.rows) (cols : ∀ j∈c, j∈a.cols ↔ j∈b.cols)
    (credit : ∀ i∈a.rows, ∀ j∈a.cols, a.payoff i j = b.payoff i j)
    (η : ℝ) (hη : 0≤η ∧ η≤1/2) (k t : ℕ) (time : t+k≤M)
    (s : State (Fin n × Fin T) X) (l : State (Fin n × Fin T) Y)
    (hs : valid t s) (hl : valid t l) (eqw : CommonWeights (r ×ˢ univ) (c ×ˢ univ) s l)
    (w : Tape (Pair (Fin n × Fin T) H M) k)
    (keep : ∀ z, let p := picks hH ((b.specialists q hT).controller rb) η k t l w z
      p.1.1 ∈ a.rows ∧ p.2.1 ∈ a.cols) :
    let ca := (a.specialists q hT).controller ra
    let cb := (b.specialists q hT).controller rb
    picks hH ca η k t s w = picks hH cb η k t l w ∧
      CommonWeights (r ×ˢ univ) (c ×ˢ univ) (replay (step hH ca η) k t s w)
        (replay (step hH cb η) k t l w) := by
  refine phase_replay hH (a.specialists q hT) (b.specialists q hT) ra rb
    (r ×ˢ univ) (c ×ˢ univ) ?_ ?_ ?_ ?_ ?_ η hη k t time s l hs hl eqw w ?_
  · intro i hi
    exact mem_product.mpr ⟨rsub (mem_product.mp hi).1, mem_univ _⟩
  · intro j hj
    exact mem_product.mpr ⟨csub (mem_product.mp hj).1, mem_univ _⟩
  · intro i hi
    change i ∈ a.rows ×ˢ (univ.erase q) ↔ i ∈ b.rows ×ˢ (univ.erase q)
    simp only [mem_product, rows _ (mem_product.mp hi).1]
  · intro j hj
    change j ∈ a.cols ×ˢ (univ.erase q) ↔ j ∈ b.cols ×ˢ (univ.erase q)
    simp only [mem_product, cols _ (mem_product.mp hj).1]
  · intro i hi j hj
    exact credit _ (mem_product.mp hi).1 _ (mem_product.mp hj).1
  · intro z
    obtain ⟨hr,hc⟩ := picks_active hH (b.specialists q hT) rb η k t l w z
    exact ⟨mem_product.mpr ⟨(keep z).1, (mem_product.mp hr).2⟩,
      mem_product.mpr ⟨(keep z).2, (mem_product.mp hc).2⟩⟩

#print axioms physical_phase_replay

end
end Paper01.SingleLog.BallotPhase
