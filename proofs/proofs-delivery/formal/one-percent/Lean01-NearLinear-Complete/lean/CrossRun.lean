import CrossHistory
import CrossCompress
import CrossHit
import ZeroErrorSampling

/-! A deterministic good-seed execution of the expanding-subgame algorithm.
The local selector gets the restricted matrix as its only payoff argument.
The two conditions on the seed are exactly the bad events of CrossHit. -/
namespace BinaryReduction.CrossRun

open Finset Paper01.Upper.IntervalSolver Paper01.SamplingNet Paper01.Upper.ZeroError
open Paper01.Full.ThresholdCounts BinaryReduction.CrossCompress BinaryReduction.CrossHistory
open BinaryReduction.CrossAverage
open scoped Classical
noncomputable section

variable {n m : ℕ} [NeZero n] {δ : ℝ}

abbrev Board (n : ℕ) := Fin n → Fin n → ℝ
abbrev Sides (n : ℕ) := BoardSets (Fin n) (Fin n)

structure Tuple (n k : ℕ) where
  a : Fin k → Fin n
  b : Fin k → Fin n
  w : ℝ

/-- Select witnesses from a board on the two local action types only. -/
private def localPick {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (B : I → J → ℝ) (hB : ∀ i j, B i j ∈ Set.Icc 0 1)
    (hI : Fintype.card I ≤ n) (hJ : Fintype.card J ≤ n) (hδ : 0 < δ) :
    {pair : (Fin (supportSize n δ) → I) × (Fin (supportSize n δ) → J) //
      (∀ j, gameValue B - δ < empirical (fun i => B i j) pair.1) ∧
      (∀ i, empirical (B i) pair.2 < gameValue B + δ)} :=
  let h := restricted_witnesses B hB hI hJ hδ
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

def valid (A : Board n) (S : Sides n) (p : Tuple n (supportSize n δ)) : Prop :=
  p.w ∈ Set.Icc 0 1 ∧
  (∀ i ∈ S.rows, empirical (A i) p.b ≤ p.w+δ) ∧
  (∀ j ∈ S.cols, p.w-δ ≤ empirical (fun i => A i j) p.a)

private def localTuple (A : Board n) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (S : Sides n) (hne : S.rows.Nonempty ∧ S.cols.Nonempty) (hδ : 0 < δ) :
    {p : Tuple n (supportSize n δ) // valid A S p} := by
  letI : Nonempty S.rows := hne.1.to_subtype
  letI : Nonempty S.cols := hne.2.to_subtype
  let B (i : S.rows) (j : S.cols) := A i j
  have hB (i : S.rows) (j : S.cols) : B i j ∈ Set.Icc 0 1 := hA i j
  let p := localPick B hB (by simpa using S.rows.card_le_univ)
    (by simpa using S.cols.card_le_univ) hδ
  let x : Mix S.rows := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary S.rows)⟩
  let y : Mix S.cols := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary S.cols)⟩
  have hs := sound_initial hB x y
  have hw := bounds_value hs.1 hs.2
  exact ⟨⟨fun t => (p.val.1 t).val, fun t => (p.val.2 t).val, gameValue B⟩,
    hw, fun i hi => (p.property.2 ⟨i,hi⟩).le,
    fun j hj => (p.property.1 ⟨j,hj⟩).le⟩

def pick (A : Board n) (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hδ : 0 < δ)
    (S : Sides n) : Tuple n (supportSize n δ) :=
  if h : S.rows.Nonempty ∧ S.cols.Nonempty then (localTuple A hA S h hδ).val
  else ⟨fun _ => 0, fun _ => 0, 0⟩

def select (A : Board n) (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hδ : 0 < δ)
    (_t : ℕ) (S : Sides n) : CrossHistory.Phase (Fin n) (Fin n) :=
  let p := pick A hA hδ S
  let hk := supportSize_pos (Nat.pos_of_ne_zero (NeZero.ne n)) hδ
  ⟨empiricalMix hk p.a, empiricalMix hk p.b, p.w⟩

def seed (r c : Fin m → Fin n) : Sides n := ⟨univ.image r, univ.image c⟩

def rowScore (A : Board n) {k : ℕ} : CrossHit.Score n k := fun b i => empirical (A i) b
def colScore (A : Board n) {k : ℕ} : CrossHit.Score n k :=
  fun a j => -empirical (fun i => A i j) a

/-- The actual run is defined before the hitting condition is imposed.
On every good seed all prefixes survive the overflow test and the concrete
average strategies have the asserted gap and value error. -/
theorem good_seed_run {T cap : ℕ} [NeZero m] [NeZero T]
    (A : Board n) (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hδ : 0 < δ)
    (r c : Fin m → Fin n)
    (hr : r ∉ CrossHit.bad (rowScore A (k := supportSize n δ)) cap m)
    (hc : c ∉ CrossHit.bad (colScore A (k := supportSize n δ)) cap m) :
    let S := seed r c
    let F := select A hA hδ
    let p := phaseAt A δ S F
    (∀ t ≤ T, capped A δ S F cap t = some (ideal A δ S F t)) ∧
    (∀ t < T, withinCap A δ cap (p t)) ∧
    |phaseMean (fun t : Fin T => (p t).w) - gameValue A| ≤ δ+1/T ∧
    fullGap A (phaseMix (fun t : Fin T => (p t).x))
      (phaseMix (fun t : Fin T => (p t).y)) ≤ 2*(δ+1/T) := by
  let S := seed r c
  let F := select A hA hδ
  let R := ideal A δ S F
  let p := phaseAt A δ S F
  have rmem (t) (u : Fin m) : r u ∈ (R t).rows :=
    rows_mono A δ S F (Nat.zero_le t) (mem_image_of_mem r (mem_univ u))
  have cmem (t) (u : Fin m) : c u ∈ (R t).cols :=
    cols_mono A δ S F (Nat.zero_le t) (mem_image_of_mem c (mem_univ u))
  have v (t) : valid A (R t) (pick A hA hδ (R t)) := by
    have hn : (R t).rows.Nonempty ∧ (R t).cols.Nonempty :=
      ⟨⟨_,rmem t 0⟩,⟨_,cmem t 0⟩⟩
    rw [pick, dif_pos hn]
    exact (localTuple A hA (R t) hn hδ).property
  have safe (t) : locallySafe A δ (R t) (p t) := by
    simpa [locallySafe, p, R, F, phaseAt, select, empirical_mean] using (v t).2
  have capOK (t) : withinCap A δ cap (p t) := by
    let q := pick A hA hδ (R t)
    have rr := CrossHit.outside_bad (rowScore A) cap r hr q.b (q.w+δ)
      (fun u => (v t).2.1 _ (rmem t u))
    have cc := CrossHit.outside_bad (colScore A) cap c hc q.a (-(q.w-δ))
      (fun u => neg_le_neg ((v t).2.2 _ (cmem t u)))
    have er : badRows A δ (p t) = level (rowScore A q.b) (q.w+δ) := by
      ext i
      simp only [badRows, level, mem_filter, mem_univ, true_and, p, R, F, phaseAt, select,
        rowScore, q, empirical_mean]
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        fun h => (Finset.mem_filter.mp h).2⟩
    have ec : badCols A δ (p t) = level (colScore A q.a) (-(q.w-δ)) := by
      ext j
      simp only [badCols, level, mem_filter, mem_univ, true_and, p, R, F, phaseAt, select,
        colScore, q, empirical_mean, neg_lt_neg_iff]
    exact ⟨er ▸ rr.le, ec ▸ cc.le⟩
  exact ⟨capped_eq A δ S F (fun t _ => capOK t), fun t _ => capOK t,
    cross_history_guarantee A δ S F hA hδ.le (fun t _ => (v t).1) (fun t _ => safe t)⟩

#print axioms good_seed_run
end
end BinaryReduction.CrossRun
