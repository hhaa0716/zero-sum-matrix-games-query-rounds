import SearchBound
import RandomTransfer
import Mathlib.Tactic.FieldSimp

namespace Paper01.SearchLower

/-- The mass required on the last row of an enabled length-k path. -/
noncomputable def massFloor (k : ℕ) (s : ℝ) : ℝ :=
  2 * (k : ℝ) * (1 / (2 * k * (k+1 : ℝ)) - 2*s)

theorem massFloor_pos {k : ℕ} {s : ℝ} (hk : 0 < k)
    (hs : s < 1 / (4 * (k:ℝ) * (k+1))) : 0 < massFloor k s := by
  have hsc : 2*(1 / (4 * (k:ℝ) * (k+1))) = 1 / (2 * (k:ℝ) * (k+1)) := by
    field_simp
    ring
  have hdiff : 0 < 1 / (2 * (k:ℝ) * (k+1)) - 2*s := by linarith
  unfold massFloor
  positivity

/-- An explicit sufficiency threshold; no dependence on the algorithm or coin law. -/
noncomputable def sizeThreshold (k : ℕ) (s : ℝ) : ℕ :=
  192*k + k + 2 + ⌈2 / massFloor k s⌉₊

theorem sufficient_size {n k : ℕ} {s : ℝ} (hk : 0 < k)
    (hs : s < 1 / (4 * (k:ℝ) * (k+1))) (hn : sizeThreshold k s ≤ n) :
    2*k+1 < n ∧ 4*(k:ℝ)+2 ≤ n ∧ 192*(k:ℝ) ≤ (n:ℝ)^2 ∧
      1 / (massFloor k s * ((n-k : ℕ) : ℝ)) ≤ 1/2 := by
  change 192*k + k + 2 + ⌈2 / massFloor k s⌉₊ ≤ n at hn
  have ha := massFloor_pos hk hs
  have hn1 : 1 ≤ n := by omega
  have hle : k ≤ n := by omega
  have hscale : 192*k ≤ n := by omega
  have hsquare : n ≤ n ^ 2 := by
    simpa [pow_two] using (Nat.mul_le_mul_left n hn1)
  have hden : 2 ≤ massFloor k s * ((n-k : ℕ) : ℝ) := by
    have hcel : ⌈2 / massFloor k s⌉₊ ≤ n-k := by omega
    have hreal : 2 / massFloor k s ≤ ((n-k : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hcel)
    rw [div_le_iff₀ ha] at hreal
    simpa [mul_comm] using hreal
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact_mod_cast (show 4*k+2 ≤ n by omega)
  · exact_mod_cast hscale.trans hsquare
  · apply (div_le_iff₀ (by linarith : 0 < massFloor k s * ((n-k : ℕ) : ℝ))).mpr
    linarith

open MeasureTheory Paper01.PathCollision Paper01.Path Paper01.Adaptive
open Paper01.RandomTransfer HiddenPath.Search HiddenPath.Truncation
open scoped Classical

/-- The true enabled path oracle; the input ranges over all row and column
permutations, while the tape (and thus the algorithm) is independent of it. -/
def enabledInput {m n : ℕ} (hn : 2*(m+1)+1 < n) (w : World n) : Cell n → ℚ :=
  oracle (labels (k := m+1) (by omega) w) true

def validOutput {Ω : Type*} {m n : ℕ} (hn : 2*(m+1)+1 < n)
    (row col : Ω → RowOutput n) (s : ℝ) (w : World n) (ω : Ω)
    (tr : Transcript (Cell n) ℚ) : Prop :=
  OrdinaryNash (fun i j => (enabledInput hn w (i,j) : ℝ)) (row ω tr) (col ω tr) s

/-- Paper 01, theorem 3 (search). Every arbitrary-coin search algorithm with
at most 2k batches which succeeds on every enabled hidden path with probability
at least 2/3 has a worst-input expected query bound q at least n²/(2304k)
whenever n ≥ sizeThreshold k s. The input family is a subset of the d=2
and unrestricted promises. The output strategies have real probabilities.
Here k = m+1; the cost and success conditions refer to the uncapped algorithm. -/
theorem randomized_search_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n rounds : ℕ}
    (hn : 2*(m+1)+1 < n) (hr : rounds ≤ 2*(m+1))
    (ask : Ω → Rule (Cell n) ℚ) (row col : Ω → RowOutput n)
    (s q : ℝ) (hs : s < 1/(4*((m:ℝ)+1)*((m:ℝ)+2)))
    (hsize : sizeThreshold (m+1) s ≤ n)
    (mcost : ∀ w, Measurable (fun ω => queryCount (history ask (enabledInput hn) rounds w ω)))
    (icost : ∀ w, Integrable
      (fun ω => (queryCount (history ask (enabledInput hn) rounds w ω) : ℝ)) μ)
    (expected : ∀ w, (∫ ω, (queryCount (history ask (enabledInput hn) rounds w ω) : ℝ) ∂μ) ≤ q)
    (mwin : ∀ w, MeasurableSet (wins ask (enabledInput hn) rounds (validOutput hn row col s) w))
    (correct : ∀ w, (2/3 : ℝ) ≤ μ.real
      (wins ask (enabledInput hn) rounds (validOutput hn row col s) w))
    : (n:ℝ)^2 / (2304*((m:ℝ)+1)) ≤ q := by
  classical
  have ha : 0 < massFloor (m+1) s := massFloor_pos (by omega) (by
    push_cast
    convert hs using 1
    ring)
  have heq : massFloor (m+1) s = terminalThreshold m s := by
    simp only [massFloor, terminalThreshold, Nat.cast_add, Nat.cast_one]
    ring
  have count : ∀ ω, ((Finset.univ.filter (fun w : World n => validOutput hn row col s w ω
      (run (capped (ask ω) ⌈12*q⌉₊) (fun _ => enabledInput hn w) rounds))).card : ℝ)
       ≤ (2*((m:ℝ)+1)*⌈12*q⌉₊/((n:ℝ)-2*((m:ℝ)+1)-1)^2
         + 1/(massFloor (m+1) s*((n:ℝ)-((m:ℝ)+1)))) * (Fintype.card (World n):ℝ) := by
    intro ω
    rw [heq]
    exact search_fraction_le m n hn (ask ω) (row ω) (col ω) rounds ⌈12*q⌉₊ hr s (heq ▸ ha)
  have hsucc : ((m+1 : ℕ) : ℝ) = (m:ℝ)+1 := by norm_num
  have hs' : s < 1 / (4*((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+1)) := by
    rw [hsucc]
    convert hs using 1
    ring
  obtain ⟨_,hfour,hscale,hterm⟩ := sufficient_size (k := m+1) (by omega) hs' hsize
  rw [Nat.cast_sub (by omega : m+1 ≤ n),hsucc] at hterm
  have hprob := average_after_capping μ ask (enabledInput hn) rounds
    (validOutput hn row col s) q _ mcost icost expected mwin correct count
  have hq : 0 ≤ q := le_trans (integral_nonneg fun ω => Nat.cast_nonneg
    (queryCount (history ask (enabledInput hn) rounds (Equiv.refl _, Equiv.refl _) ω)))
    (expected (Equiv.refl _, Equiv.refl _))
  apply quadratic_lower_bound n ((m:ℝ)+1) q (by positivity) hq
  · simpa only [hsucc] using hfour
  · simpa only [hsucc] using hscale
  · linarith only [hprob,hterm]

#print axioms randomized_search_lower

end Paper01.SearchLower
