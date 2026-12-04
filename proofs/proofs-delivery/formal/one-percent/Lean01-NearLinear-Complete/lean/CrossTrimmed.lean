import IntervalSolver
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Semiring

/-! Trimming one phase on each side of the cross-submatrix method.
Given at most one exceptional phase per pure action, the two mixed
security levels leave width 1/N + 2δ over N+1 phases. -/
namespace BinaryReduction.CrossTrimmed
open Finset Paper01.Upper.IntervalSolver
noncomputable section

private theorem sum_exception {α : Type*} [DecidableEq α] (s : Finset α)
    (b : α) {c : ℝ} (hc : 0 ≤ c) :
    (∑ t ∈ s, if t = b then c else 0) ≤ c := by
  by_cases hb : b ∈ s <;> simp [hb, hc]

abbrev Phase (N : ℕ) := Fin (N+1)

/-- A phase-average with the specified phase omitted. -/
def avgExcept {N : ℕ} (f : Phase N → ℝ) (skipped : Phase N) : ℝ :=
  (∑ t ∈ univ.erase skipped, f t) / N

private theorem sum_except {N : ℕ} (f : Phase N → ℝ) (skipped : Phase N) :
    ∑ t ∈ univ.erase skipped, f t = (∑ t, f t) - f skipped := by
  have h := sum_erase_add univ f (mem_univ skipped)
  linarith

private theorem sum_const_except {N : ℕ} (c : ℝ) (skipped : Phase N) :
    ∑ _t ∈ univ.erase skipped, c = (N : ℝ) * c := by
  simp

/-- The bounds apply even if the exceptional phase is itself omitted. -/
theorem trimmed_phase_security {N : ℕ} (hN : 0 < N)
    (w p q : Phase N → ℝ) (hi lo rowException colException : Phase N)
    (hw : ∀ t, w t ∈ Set.Icc (0:ℝ) 1)
    (hhi : ∀ t, w t ≤ w hi) (hlo : ∀ t, w lo ≤ w t)
    {δ : ℝ} (hδ : 0 ≤ δ) (hp : ∀ t, p t ≤ 1) (hq : ∀ t, 0 ≤ q t)
    (psafe : ∀ t, t ≠ rowException → p t ≤ w t + δ)
    (qsafe : ∀ t, t ≠ colException → w t - δ ≤ q t) :
    avgExcept p hi ≤ ((∑ t, w t) - w hi + 1 - w lo) / N + δ ∧
      ((∑ t, w t) - w lo - w hi) / N - δ ≤ avgExcept q lo := by
  classical
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have upper (t : Phase N) : p t ≤ (w t + δ) +
      (if t = rowException then 1 - w lo else 0) := by
    by_cases ht : t = rowException
    · simp only [if_pos ht]
      linarith [hp t, hlo t]
    · simpa [ht] using psafe t ht
  have lower (t : Phase N) : (w t - δ) -
      (if t = colException then w hi else 0) ≤ q t := by
    by_cases ht : t = colException
    · simp only [if_pos ht]
      linarith [hq t, hhi t]
    · simpa [ht] using qsafe t ht
  constructor
  · have h := sum_le_sum (s := univ.erase hi) (fun t _ => upper t)
    rw [sum_add_distrib, sum_add_distrib, sum_const_except, sum_except w hi] at h
    have he := sum_exception (univ.erase hi) rowException (sub_nonneg.mpr (hw lo).2)
    unfold avgExcept
    rw [div_le_iff₀ hNR, add_mul, div_mul_cancel₀ _ hNR.ne']
    linarith
  · have h := sum_le_sum (s := univ.erase lo) (fun t _ => lower t)
    rw [sum_sub_distrib, sum_sub_distrib, sum_const_except, sum_except w lo] at h
    have he := sum_exception (univ.erase lo) colException (hw hi).1
    unfold avgExcept
    rw [le_div_iff₀ hNR, sub_mul, div_mul_cancel₀ _ hNR.ne']
    linarith

/-- The upper and lower trimming bounds cancel the entire range of phase values. -/
theorem width {z M m δ : ℝ} {N : ℕ} (hN : 0 < N) :
    ((z-M+1-m)/N + δ) - ((z-m-M)/N - δ) = 1/(N:ℝ) + 2*δ := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

theorem target_width {s : ℝ} (hs : 0 < s) :
    1 / ((⌈1/s⌉₊ + 1 : ℕ) : ℝ) + 2 * (s^2 / (2*(1+s))) ≤ s := by
  have ha := Nat.le_ceil (1/s)
  have h1 : 0 < 1+s := by linarith
  have hb : 1 / ((⌈1/s⌉₊ + 1 : ℕ) : ℝ) ≤ s/(1+s) := by
    have hd : 0 < ((⌈1/s⌉₊ + 1 : ℕ) : ℝ) := by positivity
    apply (div_le_div_iff₀ hd h1).2
    push_cast
    have hprod := (div_le_iff₀ hs).1 ha
    nlinarith
  calc
    _ ≤ s/(1+s) + 2 * (s^2 / (2*(1+s))) := by gcongr
    _ = s := by field_simp

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The chosen retained phases form a genuine strategy on the original action space. -/
def mixExcept {N : ℕ} (hN : 0 < N) (x : Phase N → Mix I) (skipped : Phase N) : Mix I :=
  ⟨fun i => avgExcept (fun t => (x t).val i) skipped,
   fun i => div_nonneg (sum_nonneg (fun t _ => (x t).property.1 i)) (Nat.cast_nonneg _), by
    simp only [avgExcept, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    simp [(fun t => (x t).property.2), hN.ne']⟩

theorem mean_mixExcept {N : ℕ} (hN : 0 < N) (x : Phase N → Mix I) (skipped : Phase N)
    (f : I → ℝ) : mean (mixExcept hN x skipped) f =
      avgExcept (fun t => mean (x t) f) skipped := by
  unfold avgExcept mean mixExcept
  simp only [avgExcept]
  simp_rw [div_mul_eq_mul_div, sum_mul]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp only [sum_mul]

/-- Produces both trimmed strategies and computes their value estimate solely
from the restricted game values, including the last phase's value. -/
theorem game_trimmed [Nonempty I] [Nonempty J] {N : ℕ} (hN : 0 < N)
    (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (x : Phase N → Mix I) (y : Phase N → Mix J) (w : Phase N → ℝ)
    (hi lo : Phase N) (hw : ∀ t, w t ∈ Set.Icc (0:ℝ) 1)
    (hhi : ∀ t, w t ≤ w hi) (hlo : ∀ t, w lo ≤ w t)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (rowOnce : ∀ i, ∃ b, ∀ t : Phase N, t ≠ b → mean (y t) (A i) ≤ w t + δ)
    (colOnce : ∀ j, ∃ b, ∀ t : Phase N, t ≠ b → w t - δ ≤ mean (x t) (fun i => A i j)) :
    let L := ((∑ t, w t) - w lo - w hi) / N - δ
    let U := ((∑ t, w t) - w hi + 1 - w lo) / N + δ
    fullGap A (mixExcept hN x lo) (mixExcept hN y hi) ≤ 1/(N:ℝ) + 2*δ ∧
      |(L + U)/2 - gameValue A| ≤ (1/(N:ℝ) + 2*δ)/2 := by
  classical
  let L := ((∑ t, w t) - w lo - w hi) / N - δ
  let U := ((∑ t, w t) - w hi + 1 - w lo) / N + δ
  let b : State I J := ⟨L, U, mixExcept hN x lo, mixExcept hN y hi⟩
  have hsecurity (i : I) (j : J) :
      mean b.col (A i) ≤ U ∧ L ≤ mean b.row (fun a => A a j) := by
    obtain ⟨er, her⟩ := rowOnce i
    obtain ⟨ec, hec⟩ := colOnce j
    simp only [b, mean_mixExcept]
    apply trimmed_phase_security hN w _ _ hi lo er ec hw hhi hlo hδ _ _ her hec
    · intro t
      simpa using mean_mono (y t) (fun j => (hA i j).2)
    · intro t
      simpa using mean_mono (x t) (fun i => (hA i j).1)
  apply output_guarantee (b:=b)
  · exact ⟨fun j => (hsecurity (Classical.arbitrary I) j).2,
      fun i => (hsecurity i (Classical.arbitrary J)).1⟩
  · exact (width hN).le

#print axioms trimmed_phase_security
#print axioms width
#print axioms target_width
#print axioms game_trimmed
end
end BinaryReduction.CrossTrimmed
