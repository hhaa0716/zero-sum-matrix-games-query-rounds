import SingleLog.ScannerDeletion

namespace Paper01.SingleLog.PaperSlots
open Finset RectangleRun CumulativeScan RoundedTrajectory ScannerSpecialists ScanDeletion ScannerDeletion
noncomputable section
variable {n T K H M m m' : ℕ} {W W' Y Y' : Type}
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


/-- On a nonempty finite sample these cuts uniquely specify its threshold. -/
def upper (I : Finset (Fin n)) (v : Fin n → Fin T → ℚ) (b : ℚ) : Prop :=
  ∀ i ∈ I, ∀ q, v i q ≤ b

theorem cuts {I J : Finset (Fin n)} {v w : Fin n → Fin T → ℚ}
    (h : I ⊆ J) (e : v = w) (r : strictViol I w = strictViol J w) (b : ℚ) :
    upper I v b ↔ upper J w b := by
  subst v
  refine ⟨fun hb i hi q => ?_,fun hb i hi => hb i (h hi)⟩
  by_contra! lt
  exact disjoint_left.mp (strictViol_disjoint J w) hi
    (r ▸ mem_filter.mpr ⟨mem_univ _,q,fun j hj u => (hb j hj u).trans_lt lt⟩)

variable (P : Setting n T K H M)

theorem lemma24 (B : Seeds n) (A : Table n) (t : ℕ)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (horizon : t*K ≤ M) :
    ∃ Pr Pc : Finset (Fin B.size), Pr.card ≤ t*(K+1) ∧ Pc.card ≤ t*(K+1) ∧
      ∀ R C : Finset (Fin B.size), Pr ⊆ R → Pc ⊆ C →
      ∀ S : Seeds n, support S.rows = R.image B.rows → support S.cols = C.image B.cols →
        (∀ b<t, selectedAt (P.machine S) (P.machine B) A b) ∧
          (∀ a ≤ t, sameViol (P.machine S) (P.machine B) A a) ∧
          ∀ a < t, ∀ u : ℚ,
            (upper (support S.rows) (P.state S A (a+1)).rowScore u ↔
             upper (support B.rows) (P.state B A (a+1)).rowScore u) ∧
            (upper (support S.cols) (P.state S A (a+1)).colScore u ↔
             upper (support B.cols) (P.state B A (a+1)).colScore u) := by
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
  have prefixRun (b : ℕ) (hb : b ≤ t) :
      (∀ a<b, selectedAt (P.machine S) (P.machine B) A a) ∧
        sameViol (P.machine S) (P.machine B) A b := by
    apply ScanDeletion.replay _ _ _ b (P.local_replay S B A b hη
      ((Nat.mul_le_mul_right K hb).trans horizon) rs cs)
    · intro a ha
      have e : support (P.machine S).rowSample = R.image B.rows := er
      rw [e]
      exact hr R sr (subset_univ _) ⟨a,ha.trans_le hb⟩
    · intro a ha
      have e : support (P.machine S).colSample = C.image B.cols := ec
      rw [e]
      exact hc C sc (subset_univ _) ⟨a,ha.trans_le hb⟩
  refine ⟨(prefixRun t le_rfl).1, fun b hb => (prefixRun b hb).2, ?_⟩
  intro a ha u
  have e := scores_agree _ _ _ _ (prefixRun (a+1) ha).1
  constructor
  · apply cuts rs e.1 _ u
    rw [er]
    exact (hr R sr (subset_univ _) ⟨a,ha⟩).2
  · apply cuts cs e.2 _ u
    rw [ec]
    exact (hc C sc (subset_univ _) ⟨a,ha⟩).2

#print axioms lemma24
end
end Paper01.SingleLog.PaperSlots
