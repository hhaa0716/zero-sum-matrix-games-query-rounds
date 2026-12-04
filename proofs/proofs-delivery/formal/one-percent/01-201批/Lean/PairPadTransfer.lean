import PairPadGame
import PairMappedQuery

/-! A protocol on a larger matrix yields a protocol on the smaller square
by sending duplicate actions to their representative. Both the success
event and the paid number of queries are equal on each private tape. -/
namespace Paper01.PairPadTransfer
open Adaptive PathCollision ValueQueryModel NearModel MeasureTheory PairMappedQuery
open scoped Classical
noncomputable section

theorem restrict {n N : ℕ} [NeZero n] [NeZero N] (h : n ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : Task}
    {ε q : ℝ} {R : ℕ} (larger : HasAlgorithm (n:=N) μ t ε R q) :
    HasAlgorithm (n:=n) μ t ε R q := by
  obtain ⟨ask,out,perf⟩ := larger
  let f (q : Cell N) : Cell n := (PairPadGame.project h q.1,PairPadGame.project h q.2)
  let small (w : Ω) := translate f (ask w)
  let decoded (w : Ω) (tr : Transcript (Cell n) ℚ) :=
    PairPadGame.compress h t (out w (restore (ask w) tr))
  refine ⟨small, decoded, ?_⟩
  intro A binary
  let big := PairPadGame.pad h A
  have old := perf big (PairPadGame.binary h binary)
  have tr (w : Ω) : restore (ask w) (observe small R A w) = observe ask R big w :=
    restore_run f (ask w) (fun _ p => A p.1 p.2) R
  have cost (w : Ω) : queryCount (observe small R A w) = queryCount (observe ask R big w) :=
    query_count f (ask w) (fun _ p => A p.1 p.2) R
  have win : {w | Good A ε t (decoded w (observe small R A w))} =
      {w | Good big ε t (out w (observe ask R big w))} := by
    ext w
    change Good A ε t (PairPadGame.compress h t (out w (restore (ask w) (observe small R A w)))) ↔ _
    rw [tr w]
    exact (PairPadGame.good_iff h A ε t _).symm
  constructor
  · simpa only [cost] using old.mcost
  · simpa only [cost] using old.icost
  · simpa only [cost] using old.cost
  · rw [win]
    exact old.mwin
  · rw [win]
    exact old.win

#print axioms restrict
end
end Paper01.PairPadTransfer
