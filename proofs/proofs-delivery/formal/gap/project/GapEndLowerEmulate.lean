import NearExpected

/-! Fixed address maps with public answer transformations. One base
query pays for each requested entry, including off-diagonal constants.
Each decision sees exactly the transformed board's original transcript. -/
namespace Paper01.GapEndLowerEmulate
open Adaptive
variable {S L A V : Type*}

def restore (mask : L → A → V) (ask : Rule L V) : Transcript S A → Transcript L V
  | [] => []
  | batch :: past =>
    let old := restore mask ask past
    (ask past.length old).zipWith (fun q (a : S × A) => (q,mask q a.2)) batch :: old

def translate (f : L → S) (mask : L → A → V) (ask : Rule L V) : Rule S A :=
  fun t hist => (ask t (restore mask ask hist)).map f

private theorem zip_eval (f : L → S) (mask : L → A → V) (eval : S → A) (qs : List L) :
    qs.zipWith (fun q (a : S × A) => (q,mask q a.2))
      ((qs.map f).map fun q => (q,eval q)) = qs.map (fun q => (q,mask q (eval (f q)))) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]

theorem restore_run (f : L → S) (mask : L → A → V) (ask : Rule L V)
    (oracle : ℕ → S → A) (T : ℕ) :
    restore mask ask (run (translate f mask ask) oracle T) =
      run ask (fun t q => mask q (oracle t (f q))) T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [run,restore,run_length,translate,ih,zip_eval]

theorem query_count (f : L → S) (mask : L → A → V) (ask : Rule L V)
    (oracle : ℕ → S → A) (T : ℕ) :
    queryCount (run (translate f mask ask) oracle T) =
      queryCount (run ask (fun t q => mask q (oracle t (f q))) T) := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [queryCount_succ,queryCount_succ,ih]
    simp [translate,restore_run]

open MeasureTheory PathCollision ValueQueryModel Upper.SparseMatching
variable {n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
theorem observe_restore (f : Cell N → Cell n) (mask : Cell N → ℚ → ℚ)
    (ask : Ω → Rule (Cell N) ℚ) (R : ℕ) (base : MatrixInput n) (big : MatrixInput N)
    (hb : ∀ p : Cell N, big p.1 p.2 = mask p (base (f p).1 (f p).2)) (w : Ω) :
    restore mask (ask w) (observe (fun z => translate f mask (ask z)) R base w) =
      observe ask R big w := by
  simpa only [observe,← hb] using restore_run f mask (ask w) (fun _ p => base p.1 p.2) R

theorem performance (f : Cell N → Cell n) (mask : Cell N → ℚ → ℚ)
    (ask : Ω → Rule (Cell N) ℚ) (R : ℕ) (base : MatrixInput n) (big : MatrixInput N)
    (q : ℝ) (win : Set Ω) (hb : ∀ p : Cell N, big p.1 p.2 = mask p (base (f p).1 (f p).2))
    (hperf : Performance μ ask R big q win) :
    Performance μ (fun w => translate f mask (ask w)) R base q win := by
  have cost (w : Ω) : queryCount (observe (fun z => translate f mask (ask z)) R base w) =
        queryCount (observe ask R big w) := by
    simpa only [observe,← hb] using query_count f mask (ask w) (fun _ p => base p.1 p.2) R
  exact ⟨by simpa only [cost] using hperf.mcost, by simpa only [cost] using hperf.icost,
    by simpa only [cost] using hperf.cost,hperf.mwin,hperf.win⟩

#print axioms restore_run
#print axioms performance

open NearModel
open scoped Classical

/-- Private coins and expected budgets need only be controlled on the
actual finite family indexed by I. Duplicate input labels are allowed. -/
theorem restricted_transfer {I : Type*} [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℝ) (R : ℕ) (F : I → MatrixInput n) (ask : Ω → Rule (Cell n) ℚ)
    (good : I → Ω → Transcript (Cell n) ℚ → Prop)
    (perf : ∀ i, Performance μ ask R (F i) q
      {w | good i w (observe ask R (F i) w)})
    (upper : ℝ)
    (hard : ∀ w, ((Finset.univ.filter (fun i : I => good i w
      (run (capped (ask w) ⌈12*q⌉₊) (fun _ p => F i p.1 p.2) R))).card : ℝ)
        ≤ upper * (Fintype.card I : ℝ)) :
    0 ≤ q ∧ (7/12 : ℝ) ≤ upper := by
  constructor
  · let i : I := Classical.choice ‹Nonempty I›
    exact (integral_nonneg (fun w => Nat.cast_nonneg (queryCount (observe ask R (F i) w)))).trans
      (perf i).cost
  · apply RandomTransfer.average_after_capping μ ask (fun i (p : Cell n) => F i p.1 p.2) R good q
    · exact fun i => (perf i).mcost
    · exact fun i => (perf i).icost
    · exact fun i => (perf i).cost
    · exact fun i => (perf i).mwin
    · exact fun i => (perf i).win
    · exact hard

#print axioms restricted_transfer
end Paper01.GapEndLowerEmulate
