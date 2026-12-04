import PairPadGame
import PairMappedQuery
import WholeModel

/-! Restrict a larger square-matrix solver to smaller matrices in the
single-task and joint output models, preserving the original success event. -/
namespace Paper01.FrontPadNative
open Adaptive PathCollision ValueQueryModel MeasureTheory PairMappedQuery
open BinaryReduction.WholeWindow
noncomputable section
variable {n N : ℕ} [NeZero n] [NeZero N]

private def shrink (h : n ≤ N) (t : Task) : Output t N → Output t n :=
  match t with
  | .value => id
  | .gap => PairPadGame.compress h .gap
  | .both => fun z => (z.1, PairPadGame.compress h .gap z.2)

private theorem same_good (h : n ≤ N) (A : MatrixInput n) (s : ℝ) (t : Task)
    (z : Output t N) : Good (PairPadGame.pad h A) s t z ↔ Good A s t (shrink h t z) := by
  cases t with
  | value => exact PairPadGame.good_iff h A (s/2) .value z
  | gap => exact PairPadGame.good_iff h A s .gap z
  | both =>
    exact and_congr (PairPadGame.good_iff h A (s/2) .value z.1)
      (PairPadGame.good_iff h A s .gap z.2)

/-- Queries are translated in order, even when several large addresses
have the same small representative. This preserves the paid cost on each
tape exactly. The equality of the two success events also transfers its
measurability, including under the joint-task convention. -/
theorem restrict (h : n ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : InputClass} {t : Task}
    {s q : ℝ} {R : ℕ} (larger : HasAlgorithm (n:=N) μ D t s R q) :
    HasAlgorithm (n:=n) μ D t s R q := by
  obtain ⟨ask,out,perf⟩ := larger
  let f (p : Cell N) : Cell n := (PairPadGame.project h p.1, PairPadGame.project h p.2)
  let small (w : Ω) := translate f (ask w)
  let decoded (w : Ω) (tr : Transcript (Cell n) ℚ) :=
    shrink h t (out w (restore (ask w) tr))
  refine ⟨small,decoded,?_⟩
  intro A allowed
  let big := PairPadGame.pad h A
  have admitBig : Allowed D big := by
    cases D with
    | rational => exact fun i j => allowed (PairPadGame.project h i) (PairPadGame.project h j)
    | binary => exact PairPadGame.binary h allowed
  have old := perf big admitBig
  have tr (w : Ω) : restore (ask w) (observe small R A w) = observe ask R big w :=
    restore_run f (ask w) (fun _ p => A p.1 p.2) R
  have cost (w : Ω) : queryCount (observe small R A w) = queryCount (observe ask R big w) :=
    query_count f (ask w) (fun _ p => A p.1 p.2) R
  have win : {w | Good A s t (decoded w (observe small R A w))} =
      {w | Good big s t (out w (observe ask R big w))} := by
    ext w
    change Good A s t (shrink h t (out w (restore (ask w) (observe small R A w)))) ↔ _
    rw [tr w]
    exact (same_good h A s t _).symm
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
end Paper01.FrontPadNative
