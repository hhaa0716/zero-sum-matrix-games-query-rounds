import SamplingHit
import ThresholdCounts

/-! A single round of iid uniform action samples hits every sufficiently large
strict threshold set of every empirical strategy at once. Ordered samples may
repeat. The score table may be arbitrary, including a negated payoff table. -/
namespace BinaryReduction.CrossHit

open Finset Paper01.SamplingHit Paper01.Full.ThresholdCounts
open scoped Classical
noncomputable section

variable {n k m : ℕ}

/-- A score vector for each ordered empirical strategy of length k. -/
abbrev Score (n k : ℕ) := (Fin k → Fin n) → Fin n → ℝ

def heavyFamily (score : Score n k) (b : ℕ) : Finset (Finset (Fin n)) :=
  (univ.biUnion (fun x => levels (score x))).filter (fun S => b ≤ S.card)

theorem mem_heavyFamily (score : Score n k) (b : ℕ) (S : Finset (Fin n)) :
    S ∈ heavyFamily score b ↔ (∃ x t, S = level (score x) t) ∧ b ≤ S.card := by
  simp [heavyFamily, levels]

theorem heavyFamily_card (score : Score n k) (b : ℕ) :
    (heavyFamily score b).card ≤ n^k * (n+1) := by
  calc
    _ ≤ (univ.biUnion (fun x => levels (score x))).card := card_filter_le ..
    _ ≤ ∑ x, (levels (score x)).card := card_biUnion_le
    _ ≤ ∑ _x : Fin k → Fin n, (n+1) := sum_le_sum (fun x _ => by simpa using at_most (score x))
    _ = _ := by simp

def bad (score : Score n k) (b m : ℕ) : Finset (Fin m → Fin n) :=
  (heavyFamily score b).biUnion (miss m)

theorem mem_bad (score : Score n k) (b : ℕ) (w : Fin m → Fin n) :
    w ∈ bad score b m ↔ ∃ x t, b ≤ (level (score x) t).card ∧ ∀ i, score x (w i) ≤ t := by
  constructor
  · intro hw
    obtain ⟨S, hS, hw⟩ := mem_biUnion.mp hw
    obtain ⟨⟨x,t,rfl⟩,hcard⟩ := (mem_heavyFamily ..).mp hS
    exact ⟨x,t,hcard,fun i => by simpa [level] using (mem_miss.mp hw i)⟩
  · rintro ⟨x,t,hcard,hw⟩
    apply mem_biUnion.mpr
    refine ⟨level (score x) t, (mem_heavyFamily ..).mpr ⟨⟨x,t,rfl⟩,hcard⟩, ?_⟩
    exact mem_miss.mpr (fun i => by simpa [level] using (hw i))

/-- Exact index count n^k times at most n+1 different cut sets per score,
with a common random sample for all strategies and all real thresholds. -/
theorem bad_probability (score : Score n k) (b m : ℕ) (hn : 0<n) :
    ∑ w ∈ bad score b m, drawWeight (fun _ : Fin n => 1/(n:ℝ)) w ≤
      (n^k * (n+1) : ℕ) * Real.exp (-(m:ℝ) * ((b:ℝ)/n)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : ∑ _i : Fin n, 1/(n:ℝ) = 1 := by simp [hn']
  have hpos (i : Fin n) : 0 ≤ 1/(n:ℝ) := by positivity
  have heavy (S) (hS : S ∈ heavyFamily score b) :
      (b:ℝ)/n ≤ ∑ _i ∈ S, 1/(n:ℝ) := by
    have hcard : (b:ℝ) ≤ S.card := by exact_mod_cast ((mem_heavyFamily ..).mp hS).2
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr (Nat.cast_nonneg n))
  apply (any_miss_le (heavyFamily score b) id m _ hp hpos ((b:ℝ)/n) heavy).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast heavyFamily_card score b) (Real.exp_pos _).le

/-- This implication holds simultaneously, hence also for a strategy and a
threshold selected after the sampled actions and their payoffs are known. -/
theorem outside_bad (score : Score n k) (b : ℕ) (w : Fin m → Fin n)
    (hw : w ∉ bad score b m) (x : Fin k → Fin n) (t : ℝ)
    (h : ∀ i, score x (w i) ≤ t) : (level (score x) t).card < b :=
  lt_of_not_ge (fun hcard => hw ((mem_bad ..).mpr ⟨x,t,hcard,h⟩))

/-- Picking the sample length to pay the log of the family size plus log(1/ξ)
turns the previous bound into a per-input confidence guarantee. -/
theorem bad_probability_le (score : Score n k) (b m : ℕ) (hn : 0<n)
    (ξ : ℝ) (hξ : 0 < ξ)
    (budget : Real.log (n^k * (n+1) : ℕ) - Real.log ξ ≤ (m:ℝ)*((b:ℝ)/n)) :
    ∑ w ∈ bad score b m, drawWeight (fun _ : Fin n => 1/(n:ℝ)) w ≤ ξ := by
  apply (bad_probability score b m hn).trans
  have hF : 0 < (((n^k * (n+1) : ℕ)):ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos hn) (Nat.succ_pos n)
  calc
    _ = Real.exp (Real.log (n^k * (n+1) : ℕ) + -(m:ℝ)*((b:ℝ)/n)) := by
      rw [Real.exp_add, Real.exp_log hF]
    _ ≤ Real.exp (Real.log ξ) := Real.exp_le_exp.mpr (by linarith)
    _ = ξ := Real.exp_log hξ

#print axioms mem_bad
#print axioms bad_probability
#print axioms bad_probability_le

end
end BinaryReduction.CrossHit
