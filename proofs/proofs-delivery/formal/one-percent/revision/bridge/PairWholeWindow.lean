import WholeWindow
import PairEndToEnd

/-! The sharpened one-percent window for both input classes and all three
tasks. The joint lower bound counts joint wins on each private tape before
averaging, so no measurability of the separate value event is needed. -/
namespace BinaryReduction.PairWholeWindow

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open MeasureTheory
open scoped Classical

private theorem joint_obstruction {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [Nonempty I]
    (R : ℕ) (q u : ℝ) (F : I → MatrixInput n) (binary : ∀ i, NearModel.Binary (F i))
    (risk : PairExpected.HardAt .value (1/200) R ⌈12*q⌉₊ F u)
    (small : u < 7/12) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ WholeWindow.HasAlgorithm (n:=n) μ .binary .both (1/100) R q := by
  rintro ⟨ask, out, perf⟩
  have hp (i : I) := perf (F i) (binary i)
  apply not_le_of_gt small
  apply RandomTransfer.average_after_capping μ ask (fun i (p : Cell n) => F i p.1 p.2) R
    (fun i w tr => WholeWindow.Good (F i) (1/100) .both (out w tr)) q u
  · exact fun i => (hp i).mcost
  · exact fun i => (hp i).icost
  · exact fun i => (hp i).cost
  · exact fun i => (hp i).mwin
  · exact fun i => (hp i).win
  · intro w
    apply le_trans _ (risk (ask w) (fun tr => (out w tr).1))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    have h := (Finset.mem_filter.mp hi).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert h using 1; norm_num⟩

private theorem joint_lower {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (R : ℕ) (q : ℕ → ℝ) (hq : NearModel.NearLinear q)
    (runs : WholeWindow.Family μ .binary .both (1/100) R q) : 201 ≤ R := by
  by_contra! hr
  obtain ⟨N,hN,small⟩ := PairScaleReady.choose q hq
  let m := PairScale.n N
  let : NeZero m := ⟨(PairEnvelope.dim_pos hN).ne'⟩
  let : NeZero (PairScale.d N) := ⟨(PairScale.parameters hN).1.ne'⟩
  let board := PairBase.board (n:=m) (d:=PairScale.d N) 99 (PairScale.t N)
    (PairScale.m N) (PairScale.g N)
  let F (z : Bool × PairBase.World m (PairScale.d N)) := board z.1 z.2
  have binary (z) : NearModel.Binary (F z) := PairBase.binary _ _ _ _ _ _
  have hard := (PairFinite.certificates (B:=⌈12*q m⌉₊) hN (show R≤200 by omega)).1
  have hm : 0 ≤ PairScaleReady.mass N := by unfold PairScaleReady.mass; positivity
  have bad : 1/2 + PairEnvelope.collision N ⌈12*q m⌉₊ + PairEnvelope.density N < 7/12 := by
    change 1/2 + (⌈12*q (PairScale.n N)⌉₊:ℝ)*PairScale.envelope N + PairScaleReady.density N < 7/12
    linarith only [small,hm]
  exact joint_obstruction R (q m) _ F binary hard bad (μ m) (runs m (PairEnvelope.dim_pos hN))

/-- For every input class and task, a near-linear expected budget requires
at least 201 batches at one-percent precision. -/
theorem lower (D : WholeWindow.InputClass) (t : WholeWindow.Task) (R : ℕ)
    (h : WholeWindow.Admissible D t (1/100) R) : 201 ≤ R := by
  obtain ⟨Ω, spaces, μ, hp, q, hq, hrun⟩ := h
  let := spaces
  let := hp
  have H := WholeWindow.restrict_binary hrun
  cases t with
  | value =>
    apply PairExpected.necessary (t:=.value) (ε:=1/200)
      (fun hr q hq => (PairEndToEnd.excluded hr q hq).1)
    refine ⟨Ω, spaces, μ, hp, q, hq, ?_⟩
    change NearModel.Family μ .value ((1/100:ℝ)/2) (fun _ => R) q at H
    rwa [show (1/100:ℝ)/2 = 1/200 by norm_num] at H
  | gap =>
    exact PairExpected.necessary (t:=.gap) (ε:=1/100)
      (fun hr q hq => (PairEndToEnd.excluded hr q hq).2) ⟨Ω, spaces, μ, hp, q, hq, H⟩
  | both => exact joint_lower μ R q hq H

/-- Each of the six least feasible caps is in [201,203]. -/
theorem one_percent (D : WholeWindow.InputClass) (t : WholeWindow.Task) :
    201 ≤ WholeWindow.optimal D t (1/100) ∧ WholeWindow.optimal D t (1/100) ≤ 203 :=
  ⟨lower D t _ (WholeWindow.optimal_isLeast D t (1/100) (by norm_num) (by norm_num)).1,
   (WholeWindow.one_percent D t).2⟩

#print axioms lower
#print axioms one_percent
end BinaryReduction.PairWholeWindow
