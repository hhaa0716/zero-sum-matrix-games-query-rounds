import SingleLog.ScannerSpecialists
import SingleLog.BallotDeletion
import SingleLog.ScanDeletion

/-! Sample deletion for the cumulative scanner with the actual rounded
selection rule. The row and column ballots and the input board stay fixed. -/
namespace Paper01.SingleLog.ScannerDeletion
open Finset RectangleRun CumulativeScan RoundedTrajectory ScannerSpecialists ScanDeletion
noncomputable section
variable {n T K H M : ℕ}

/-- Labels left available for comparison after removing a subset of the
initial sample slots. Labels absent from the larger sample remain available. -/
def sharedLabels {I : Type*} [Fintype I] [DecidableEq I] (small big : Finset I) : Finset I :=
  univ \ (big \ small)

theorem retained_agreement {I : Type*} [Fintype I] [DecidableEq I]
    (small big V : Finset I) (hsub : small ⊆ big) (hdis : Disjoint big V) :
    small ∪ V ⊆ sharedLabels small big ∧
    (∀ i ∈ sharedLabels small big, i ∈ small ∪ V ↔ i ∈ big ∪ V) ∧
    small ∪ V ⊆ big ∪ V ∧
    (∀ i ∈ big ∪ V, (i ∈ big → i ∈ small) → i ∈ small ∪ V) := by
  have incl : small ∪ V ⊆ big ∪ V := union_subset_union_left hsub
  refine ⟨?_, ?_, incl, ?_⟩
  · intro i hi
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    intro lost
    obtain ⟨hb,hs⟩ := mem_sdiff.mp lost
    rcases mem_union.mp hi with sm | viol
    · exact hs sm
    · exact disjoint_left.mp hdis hb viol
  · intro i hi
    refine ⟨fun h => incl h, ?_⟩
    intro h
    rcases mem_union.mp h with hb | hv
    · apply mem_union_left
      by_contra hs
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨hb,hs⟩)
    · exact mem_union_right _ hv
  · intro i hi preserve
    exact mem_union.mpr ((mem_union.mp hi).imp_left preserve)

/-- All omitted-stage copies of every common physical action agree.
Unseen actions which may wake up in a later stage can be tracked too. -/
def Shared (rr cc : Finset (Fin n)) (s b : Wealth n T) : Prop :=
  (∀ i ∈ rr, ∀ q : Fin T, s.row (i,q) = b.row (i,q)) ∧
  (∀ j ∈ cc, ∀ q : Fin T, s.col (j,q) = b.col (j,q))

def microPick (hH : 2^M ≤ H) (η : ℝ) (C : Controller (Copy n T) Unit)
    (s : Wealth n T) (tape : ℕ → Pair (Copy n T) H M) (offset k : ℕ) :=
  pick hH C (offset+k) (micro hH η C s tape offset k) (tape k)

theorem micro_valid (hH : 2^M ≤ H) (η : ℝ) (hη : 0≤η ∧ η≤1/2)
    (C : Controller (Copy n T) Unit) (s : Wealth n T) (tape : ℕ → Pair (Copy n T) H M)
    (offset : ℕ) (hs : valid offset s) (k : ℕ) :
    valid (offset+k) (micro hH η C s tape offset k) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact step_valid hH C hη (offset+k) _ (tape k) ih

/-- The actual cumulative scanner's two raw microtrajectories use the same
phase tape, with time offset inherited from previous phases. The only
survival hypothesis concerns physical labels of winners on the large run. -/
theorem micro_agree (hH : 2^M≤H) (hT : 1<T)
    (sr sc br bc rr cc : Finset (Fin n))
    (hsr : sr.Nonempty) (hsc : sc.Nonempty) (hbr : br.Nonempty) (hbc : bc.Nonempty)
    (q : ℕ) (A B : Table n)
    (subR : sr ⊆ rr) (subC : sc ⊆ cc)
    (actR : ∀ i∈rr, i∈sr ↔ i∈br) (actC : ∀ j∈cc, j∈sc ↔ j∈bc)
    (credit : ∀ i∈sr, ∀ j∈sc, A (i,j) = B (i,j))
    (η : ℝ) (hη : 0≤η ∧ η≤1/2) (offset K : ℕ) (horizon : offset+K ≤ M)
    (s b : Wealth n T) (vs : valid offset s) (vb : valid offset b) (initial : Shared rr cc s b)
    (tape : ℕ → Pair (Copy n T) H M)
    (keep : ∀ k<K,
      let p := microPick hH η (phaseController br bc hbr hbc q B hT) b tape offset k
      p.1.1 ∈ sr ∧ p.2.1 ∈ sc) :
    let C := phaseController sr sc hsr hsc q A hT
    let D := phaseController br bc hbr hbc q B hT
    (∀ k<K, microPick hH η C s tape offset k = microPick hH η D b tape offset k) ∧
      Shared rr cc (micro hH η C s tape offset K) (micro hH η D b tape offset K) := by
  let C := phaseController sr sc hsr hsc q A hT
  let D := phaseController br bc hbr hbc q B hT
  let ss := micro hH η C s tape offset
  let bb := micro hH η D b tape offset
  have advance (k : ℕ) (hk : k<K) (old : Shared rr cc (ss k) (bb k)) :
      microPick hH η C s tape offset k = microPick hH η D b tape offset k ∧
        Shared rr cc (ss (k+1)) (bb (k+1)) := by
    let p := microPick hH η D b tape offset k
    have ra : p.1 ∈ active br q :=
      ScannerSpecialists.choose_mem hH _ (D.rows_ne (offset+k) (bb k)) _ (tape k).1
    have ca : p.2 ∈ active bc q :=
      ScannerSpecialists.choose_mem hH _ (D.cols_ne (offset+k) (bb k)) _ (tape k).2
    have kr : p.1 ∈ active sr q := mem_active.mpr ⟨(keep k hk).1, (mem_active.mp ra).2⟩
    have kc : p.2 ∈ active sc q := mem_active.mpr ⟨(keep k hk).2, (mem_active.mp ca).2⟩
    have widen {x : Wealth n T} (h : valid (offset+k) x) : valid M x :=
      ⟨fun i => RawWeightBounds.weaken_range (by omega) (h.1 i),
       fun j => RawWeightBounds.weaken_range (by omega) (h.2 j)⟩
    have next := BallotDeletion.step_after_deletion hH C D (offset+k) (ss k) (bb k) (tape k) η
      (rr ×ˢ univ) (cc ×ˢ univ) (widen (micro_valid hH η hη C s tape offset vs k))
      (widen (micro_valid hH η hη D b tape offset vb k))
      (fun i hi => mem_product.mpr ⟨subR (mem_active.mp hi).1, mem_univ _⟩)
      (fun j hj => mem_product.mpr ⟨subC (mem_active.mp hj).1, mem_univ _⟩)
      (fun i hi => by
        change i ∈ active sr q ↔ i ∈ active br q
        simp only [mem_active, actR _ (mem_product.mp hi).1])
      (fun j hj => by
        change j ∈ active sc q ↔ j ∈ active bc q
        simp only [mem_active, actC _ (mem_product.mp hj).1])
      (fun i hi => old.1 i.1 (mem_product.mp hi).1 i.2)
      (fun j hj => old.2 j.1 (mem_product.mp hj).1 j.2)
      (fun i hi j hj => by
        change payoff A i j = payoff B i j
        simp only [payoff, credit _ (mem_active.mp hi).1 _ (mem_active.mp hj).1])
      kr kc
    exact ⟨next.1, fun i hi r => next.2.1 (i,r) (mem_product.mpr ⟨hi,mem_univ _⟩),
      fun j hj r => next.2.2 (j,r) (mem_product.mpr ⟨hj,mem_univ _⟩)⟩
  have states (k : ℕ) (hk : k≤K) : Shared rr cc (ss k) (bb k) := by
    induction k with
    | zero => exact initial
    | succ k ih => exact (advance k (by omega) (ih (by omega))).2
  exact ⟨fun k hk => (advance k hk (states k hk.le)).1, states K le_rfl⟩

structure Seeds (n : ℕ) where
  size : ℕ
  pos : 0<size
  rows : Fin size → Fin n
  cols : Fin size → Fin n

structure Setting (n T K H M : ℕ) where
  stages : 1<T
  capacity : 2^M≤H
  rate : ℝ
  ballots : Ballots n T K H M

namespace Setting
variable (P : Setting n T K H M)

def machine (S : Seeds n) := scanner S.rows S.cols S.pos P.stages P.capacity P.rate P.ballots
def state (S : Seeds n) (A : Table n) := (P.machine S).algorithm.stage A
def rows (S : Seeds n) (A : Table n) (a : ℕ) := retained S.rows (P.state S A a).rowViol
def cols (S : Seeds n) (A : Table n) (a : ℕ) := retained S.cols (P.state S A a).colViol
def board (S : Seeds n) (A : Table n) (a : ℕ) :=
  Algorithm.mask (P.rows S A a ×ˢ P.cols S A a) A
def frame (S : Seeds n) (A : Table n) (a : ℕ) : Controller (Copy n T) Unit :=
  phaseController (P.rows S A a) (P.cols S A a)
    (retained_nonempty _ _ S.pos) (retained_nonempty _ _ S.pos) a (P.board S A a) P.stages

private theorem time_eq (S : Seeds n) (A : Table n) (a : ℕ) : (P.state S A a).time = a :=
  (P.machine S).stage_time A a

private def weight (S : Seeds n) (A : Table n) (a k : ℕ) :=
  micro P.capacity P.rate (P.frame S A a) (P.state S A a).memory
    (stageTape P.ballots a) (a*K) k

private def winner (S : Seeds n) (A : Table n) (a k : ℕ) :=
  microPick P.capacity P.rate (P.frame S A a) (P.state S A a).memory
    (stageTape P.ballots a) (a*K) k

private theorem trace_eq (S : Seeds n) (A : Table n) (a k : ℕ) :
    trace S.rows S.cols S.pos P.stages P.capacity P.rate P.ballots (P.state S A a) (P.board S A a) k =
      P.weight S A a k := by
  simp only [trace, controller, P.time_eq, weight, frame, rows, cols]

private theorem next_memory (S : Seeds n) (A : Table n) (a : ℕ) :
    (P.state S A (a+1)).memory = P.weight S A a K := P.trace_eq S A a K

private theorem chosen_eq (S : Seeds n) (A : Table n) (a : ℕ) (k : Fin K) :
    chosen S.rows S.cols S.pos P.stages P.capacity P.rate P.ballots
      (P.state S A a) (P.board S A a) k = P.winner S A a k := by
  simp only [chosen, P.trace_eq, controller, P.time_eq, winner, microPick, weight, frame, rows, cols]

private theorem label_eq (S : Seeds n) (A : Table n) (a : ℕ) (k : Fin K) :
    ((P.machine S).selections A a).row k = (P.winner S A a k).1.1 ∧
    ((P.machine S).selections A a).col k = (P.winner S A a k).2.1 := by
  have q := P.chosen_eq S A a k
  exact ⟨congrArg (fun z : Copy n T × Copy n T => z.1.1) q,
    congrArg (fun z : Copy n T × Copy n T => z.2.1) q⟩

theorem state_valid (hη : 0≤P.rate ∧ P.rate≤1/2) (S : Seeds n) (A : Table n) (a : ℕ) :
    valid (a*K) (P.state S A a).memory := by
  induction a with
  | zero => simp [state, machine, scanner, Algorithm.stage, Local.algorithm, valid, inRange]
  | succ a ih =>
    rw [P.next_memory, Nat.succ_mul]
    exact micro_valid P.capacity P.rate hη _ _ _ (a*K) ih K

private def jointWeights (S B : Seeds n) (A : Table n) (a : ℕ) : Prop :=
  Shared (sharedLabels (support S.rows) (support B.rows))
    (sharedLabels (support S.cols) (support B.cols)) (P.state S A a).memory (P.state B A a).memory

private theorem phase_agreement (S B : Seeds n) (A : Table n) (a : ℕ)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (time : (a+1)*K ≤ M)
    (subR : support S.rows ⊆ support B.rows) (subC : support S.cols ⊆ support B.cols)
    (viol : sameViol (P.machine S) (P.machine B) A a) (old : P.jointWeights S B A a)
    (survive : ∀ k : Fin K, ((P.machine B).selections A a).row k ∈ P.rows S A a ∧
      ((P.machine B).selections A a).col k ∈ P.cols S A a) :
    selectedAt (P.machine S) (P.machine B) A a ∧ P.jointWeights S B A (a+1) := by
  obtain ⟨vr,vc⟩ := viol
  change (P.state S A a).rowViol = (P.state B A a).rowViol at vr
  change (P.state S A a).colViol = (P.state B A a).colViol at vc
  have ex := (P.machine B).excluded A a
  have r := retained_agreement (support S.rows) (support B.rows) (P.state B A a).rowViol subR ex.1
  have c := retained_agreement (support S.cols) (support B.cols) (P.state B A a).colViol subC ex.2
  have re : P.rows S A a = support S.rows ∪ (P.state B A a).rowViol := by simp only [rows, retained, vr]
  have ce : P.cols S A a = support S.cols ∪ (P.state B A a).colViol := by simp only [cols, retained, vc]
  have answer (i : Fin n) (ir : i ∈ P.rows S A a) (j : Fin n) (jc : j ∈ P.cols S A a) :
      P.board S A a (i,j) = P.board B A a (i,j) := by
    have ir' : i ∈ P.rows B A a := r.2.2.1 (re ▸ ir)
    have jc' : j ∈ P.cols B A a := c.2.2.1 (ce ▸ jc)
    simp [board, Algorithm.mask, ir,jc,ir',jc']
  have keep (k : ℕ) (hk : k<K) :
      (P.winner B A a k).1.1 ∈ P.rows S A a ∧ (P.winner B A a k).2.1 ∈ P.cols S A a := by
    have e := P.label_eq B A a ⟨k,hk⟩
    exact ⟨e.1 ▸ (survive ⟨k,hk⟩).1, e.2 ▸ (survive ⟨k,hk⟩).2⟩
  have g := micro_agree P.capacity P.stages
    (P.rows S A a) (P.cols S A a) (P.rows B A a) (P.cols B A a) _ _
    (retained_nonempty _ _ S.pos) (retained_nonempty _ _ S.pos)
    (retained_nonempty _ _ B.pos) (retained_nonempty _ _ B.pos) a (P.board S A a) (P.board B A a)
    (re ▸ r.1) (ce ▸ c.1) (re ▸ r.2.1) (ce ▸ c.2.1) answer P.rate hη (a*K) K
    (by simpa only [Nat.succ_mul] using time)
    (P.state S A a).memory (P.state B A a).memory (P.state_valid hη S A a) (P.state_valid hη B A a)
    old (stageTape P.ballots a) keep
  have wins (k : Fin K) : P.winner S A a k = P.winner B A a k := g.1 k k.isLt
  constructor
  · constructor
    · funext k
      exact (P.label_eq S A a k).1.trans
        ((congrArg (fun z : Copy n T × Copy n T => z.1.1) (wins k)).trans (P.label_eq B A a k).1.symm)
    · funext k
      exact (P.label_eq S A a k).2.trans
        ((congrArg (fun z : Copy n T × Copy n T => z.2.1) (wins k)).trans (P.label_eq B A a k).2.symm)
  · unfold jointWeights
    rw [P.next_memory, P.next_memory]
    exact g.2

/-- The shortened and original samples can have different cardinalities.
Every earlier selection, every prefix violation set, and the original
current seed winners are the data supplied by the witness induction. -/
theorem local_replay (S B : Seeds n) (A : Table n) (t : ℕ)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (horizon : t*K ≤ M)
    (subR : support S.rows ⊆ support B.rows) (subC : support S.cols ⊆ support B.cols) :
    LocalReplay (P.machine S) (P.machine B) A t := by
  intro a ha past viol keepR keepC
  have inside (F : Seeds n) (b : ℕ) (k : Fin K) :
      ((P.machine F).selections A b).row k ∈ P.rows F A b ∧
      ((P.machine F).selections A b).col k ∈ P.cols F A b :=
    mem_product.mp (ScannerSpecialists.inside F.rows F.cols F.pos P.stages P.capacity
      P.rate P.ballots A b k)
  have budget (b : ℕ) (hb : b<t) : (b+1)*K ≤ M :=
    (Nat.mul_le_mul_right K (by omega : b+1≤t)).trans horizon
  have weights (b : ℕ) (hb : b≤a) : P.jointWeights S B A b := by
    induction b with
    | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | succ b ih =>
      have lt : b<a := by omega
      obtain ⟨r,c⟩ := past b lt
      apply (P.phase_agreement S B A b hη (budget b (by omega)) subR subC (viol b (by omega))
        (ih (by omega)) ?_).2
      intro k
      exact ⟨congrFun r k ▸ (inside S b k).1, congrFun c k ▸ (inside S b k).2⟩
  apply (P.phase_agreement S B A a hη (budget a ha) subR subC (viol a le_rfl)
    (weights a le_rfl) ?_).1
  intro k
  obtain ⟨vr,vc⟩ := viol a le_rfl
  change (P.state S A a).rowViol = (P.state B A a).rowViol at vr
  change (P.state S A a).colViol = (P.state B A a).colViol at vc
  constructor
  · rcases mem_union.mp (inside B a k).1 with seed | new
    · exact mem_union_left _ (keepR k seed)
    · exact mem_union_right _ (vr.symm ▸ new)
  · rcases mem_union.mp (inside B a k).2 with seed | new
    · exact mem_union_left _ (keepC k seed)
    · exact mem_union_right _ (vc.symm ▸ new)

#print axioms local_replay

/-- A fixed full run determines a pair of small protection sets before the
retained slots or their new numbering are chosen. Repeated physical labels
are allowed in both samples. -/
theorem protected_replay (B : Seeds n) (A : Table n) (t : ℕ)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (horizon : t*K ≤ M) :
    ∃ Pr Pc : Finset (Fin B.size), Pr.card ≤ t*(K+1) ∧ Pc.card ≤ t*(K+1) ∧
      ∀ R C : Finset (Fin B.size), Pr ⊆ R → Pc ⊆ C →
      ∀ S : Seeds n, support S.rows = R.image B.rows → support S.cols = C.image B.cols →
        (∀ b<t, selectedAt (P.machine S) (P.machine B) A b) ∧
          sameViol (P.machine S) (P.machine B) A t := by
  let : NeZero T := ⟨by have := P.stages; omega⟩
  let : NeZero B.size := ⟨B.pos.ne'⟩
  obtain ⟨Pr,_,br,hr⟩ := ScanWitness.protect_run t univ B.rows univ_nonempty
    (fun a => ((P.machine B).selections A a).row) (fun a => (P.state B A (a+1)).rowScore)
  obtain ⟨Pc,_,bc,hc⟩ := ScanWitness.protect_run t univ B.cols univ_nonempty
    (fun a => ((P.machine B).selections A a).col) (fun a => (P.state B A (a+1)).colScore)
  refine ⟨Pr,Pc,br,bc,?_⟩
  intro R C sr sc S er ec
  have rs : support S.rows ⊆ support B.rows := er ▸ image_subset_image (subset_univ _)
  have cs : support S.cols ⊆ support B.cols := ec ▸ image_subset_image (subset_univ _)
  apply ScanDeletion.replay _ _ _ t (P.local_replay S B A t hη horizon rs cs)
  · intro a ha
    have e : support (P.machine S).rowSample = R.image B.rows := er
    rw [e]
    exact hr R sr (subset_univ _) ⟨a,ha⟩
  · intro a ha
    have e : support (P.machine S).colSample = C.image B.cols := ec
    rw [e]
    exact hc C sc (subset_univ _) ⟨a,ha⟩

#print axioms protected_replay
end Setting
end
end Paper01.SingleLog.ScannerDeletion
