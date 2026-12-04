import SparseCost
import SparseCostScale
import IntervalSolver

/-! Composition of threshold trials, charged on the very same run that
produces the final strategies and value estimate. This module keeps the
ordered list of requests, including the endpoint-dependent choice of later
trials. A trial can carry either normal sparse reads or a full-table fallback. -/

namespace Paper01.Upper.SparseOuter

open Finset IntervalSolver StageBudget SparseCostScale
open scoped Classical
noncomputable section

abbrev Table (n : ℕ) := Fin n → Fin n → ℝ
abbrev Requests (n : ℕ) := List (Finset (Fin n × Fin n))
abbrev Raw (n : ℕ) := Sum (Fin n → ℝ) (Fin n → ℝ)

structure Trial (n : ℕ) where
  output : Raw n
  reads : Requests n

def gives {n : ℕ} (A : Table n) (v ε : ℝ) : Raw n → Prop
  | .inl x => x ∈ stdSimplex ℝ (Fin n) ∧ ∀ j, v-ε ≤ ∑ i, x i * A i j
  | .inr y => y ∈ stdSimplex ℝ (Fin n) ∧ ∀ i, ∑ j, A i j * y j ≤ v+ε

def asMix {n : ℕ} (defaultMix : Mix (Fin n)) (x : Fin n → ℝ) : Mix (Fin n) :=
  if h : x ∈ stdSimplex ℝ (Fin n) then ⟨x, h⟩ else defaultMix

def reply {n : ℕ} (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n)
    (_ : ℕ) (state : State (Fin n) (Fin n)) : Reply (Fin n) (Fin n) :=
  match (stage (midpoint state) (error state)).output with
  | .inl a => .inl (asMix x a)
  | .inr a => .inr (asMix y a)

abbrev stateAt {n : ℕ} (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n) (j : ℕ) :=
  IntervalSolver.run (reply x y stage) x y j

def trialAt {n : ℕ} (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n) (j : ℕ) : Trial n :=
  let b := stateAt x y stage j
  stage (midpoint b) (error b)

theorem opening_error {n : ℕ} (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n) (j : ℕ) :
    error (stateAt x y stage j) = tolerance j := by
  unfold error tolerance
  rw [run_width]
  rfl

def trace {n : ℕ} (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n) : ℕ → Requests n
  | 0 => []
  | j+1 => trace x y stage j ++ (trialAt x y stage j).reads

theorem trace_length {n : ℕ} (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n) (N : ℕ) :
    (trace x y stage N).length = ∑ j ∈ range N, (trialAt x y stage j).reads.length := by
  induction N with
  | zero => simp [trace]
  | succ N ih => simp [trace, ih, sum_range_succ]

theorem trace_raw {n : ℕ} (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n) (N : ℕ) :
    ((trace x y stage N).map card).sum = ∑ j ∈ range N, ((trialAt x y stage j).reads.map card).sum := by
  induction N with
  | zero => simp [trace]
  | succ N ih => simp [trace, ih, sum_range_succ]

def entriesBound (n d : ℕ) (s : ℝ) : ℝ :=
  (35 * n * (d:ℝ)^2) * ((8/5:ℝ)^(3/2:ℝ) / ((8/5:ℝ)^(3/2:ℝ)-1)) * (8/s)^(3/2:ℝ)

def roundsBound (s : ℝ) : ℝ :=
  (((2:ℝ) + 2*(Real.sqrt 4+1)) * (Real.sqrt (8/5) / (Real.sqrt (8/5)-1)) *
    Real.sqrt 8) / Real.sqrt s

theorem reply_good {n : ℕ} (A : Table n) (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n)
    (j : ℕ) (st : State (Fin n) (Fin n))
    (h : gives A (midpoint st) (error st) (stage (midpoint st) (error st)).output) :
    good A st (reply x y stage j st) := by
  cases hres : (stage (midpoint st) (error st)).output with
  | inl a =>
    rw [hres] at h
    obtain ⟨hs, sec⟩ := h
    simpa only [reply, hres, good, asMix, dif_pos hs, lower, mean] using sec
  | inr a =>
    rw [hres] at h
    obtain ⟨hs, sec⟩ := h
    simpa only [reply, hres, good, asMix, dif_pos hs, upper, mean, mul_comm (a _) ] using sec

/-- Standard-paper accuracy and both resource bounds are established for a
single ordered, adaptive sequence of trial responses and reads. Per-stage
conditions are required only on visited states and positive tolerances. -/
theorem compose {n d : ℕ} [Nonempty (Fin n)] (A : Table n)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (x y : Mix (Fin n)) (stage : ℝ → ℝ → Trial n)
    (s : ℝ) (hd : 1 ≤ d) (hs : 0 < s) (hsmall : s < 1)
    (per : ∀ j < stages s hs, let st := stateAt x y stage j
      let step := trialAt x y stage j
      gives A (midpoint st) (error st) step.output ∧
      step.reads.length ≤ trialBatches 2 2 4 j ∧
      (((step.reads.map card).sum : ℕ) : ℝ) ≤ costEnvelope n d (tolerance j)) :
    let N := stages s hs
    let out := stateAt x y stage N
    let qs := trace x y stage N
    fullGap A out.row out.col ≤ s ∧ |midpoint out - gameValue A| ≤ s/2 ∧
    (qs.length : ℝ) ≤ roundsBound s ∧ ((qs.map card).sum:ℝ) ≤ entriesBound n d s ∧
    ((SparseCost.newCost ∅ qs : ℕ) : ℝ) ≤ min (n^2:ℝ) (entriesBound n d s) := by
  dsimp only
  let N := stages s hs
  let qs := trace x y stage N
  have correct := stopped_solver hA (reply x y stage) x y hs
    (fun j hj => reply_good A x y stage j _ (per j hj).1)
  have raw : ((qs.map card).sum:ℝ) ≤ entriesBound n d s := by
    dsimp only [qs]
    rw [trace_raw, Nat.cast_sum]
    exact (sum_le_sum (fun j hj => (per j (mem_range.mp hj)).2.2)).trans
      (SparseCostScale.all_stages hd hs hsmall)
  have rounds : (qs.length : ℝ) ≤ roundsBound s := by
    dsimp only [qs]
    rw [trace_length, Nat.cast_sum]
    exact (sum_le_sum (fun j hj => by exact_mod_cast (per j (mem_range.mp hj)).2.1)).trans
      (rounded_batch_bound 2 2 hs hsmall (by norm_num : (0:ℝ) ≤ 4))
  exact ⟨correct.1, correct.2, rounds, raw, le_min
    (by exact_mod_cast SparseCost.cache_le_square (∅ : Finset (SparseCost.Cell n)) qs)
    ((by exact_mod_cast SparseCost.cache_le_raw (∅ : Finset (SparseCost.Cell n)) qs :
        (SparseCost.newCost ∅ qs : ℝ) ≤ (qs.map card).sum).trans raw)⟩

#print axioms compose
end
end Paper01.Upper.SparseOuter
