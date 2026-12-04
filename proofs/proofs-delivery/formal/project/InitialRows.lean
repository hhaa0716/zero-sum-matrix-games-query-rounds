import RowSampling
import DrawCounts
import DenseRun

/-! The initial row survey in §4. A batch samples K independent uniform rows
when K<n and reads all rows when n≤K. Reading redundant sample positions costs
at most K whole rows. The good event is exactly the later trace's survey
property for the actual initial row set. -/
namespace Paper01.InitialRows
open Finset SamplingHit RowSampling DrawCounts
open Paper01.Upper.DenseRun
open scoped BigOperators Classical

def readRows (K n : ℕ) (w : Fin K → Fin n) : Finset (Fin n) :=
  if n ≤ K then univ else univ.image w

def initialSet (K n : ℕ) (w : Fin K → Fin n) : Set (Fin n) :=
  readRows K n w
def InitialGood {n : ℕ} (A : Fin n → Fin n → ℝ) (v δ : ℝ) (K : ℕ)
    (B : Set (Fin n)) : Prop :=
  ∀ y, feasible A B (v+δ) y → (univ.filter (fun i => v+3*δ < DTdot y (A i))).card ≤ K

theorem sampled_mem {K n : ℕ} (w : Fin K → Fin n) (t : Fin K) : w t ∈ initialSet K n w := by
  change w t ∈ readRows K n w
  unfold readRows
  split
  · exact mem_univ _
  · exact mem_image.mpr ⟨t,mem_univ _,rfl⟩

/-- The actual number of distinct complete rows read in the first batch. -/
theorem initial_card {K n : ℕ} (w : Fin K → Fin n) :
    (readRows K n w).card ≤ min K n := by
  unfold readRows
  split
  next h => simp [min_eq_right h]
  next h =>
    rw [min_eq_left (by omega)]
    exact (card_image_le.trans (by simp))
/-- If all rows are read the survey property holds deterministically. -/
theorem full_survey {n K : ℕ} (A : Fin n → Fin n → ℝ) (v δ : ℝ) (hn : n ≤ K)
    (w : Fin K → Fin n) : InitialGood A v δ K (initialSet K n w) := by
  intro y _
  exact (show (univ.filter (fun i => v+3*δ < DTdot y (A i))).card ≤ n by
    simpa using card_le_univ (univ.filter (fun i => v+3*δ < DTdot y (A i)))).trans hn

/-- Self-consistency of using K both as the number of samples and as the
mark cap is encoded by the single explicit entropy inequality K*(K/n).
The input matrix and the trial threshold v are arbitrary, so this applies
after conditioning on the earlier sampling history. -/
theorem initial_good_probability {n : ℕ} [NeZero n]
    (A : Fin n → Fin n → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (v δ ξ : ℝ) (hd : 0 < δ) (hξ : 0 < ξ) (K : ℕ)
    (entropy : (netSize n δ:ℝ)*Real.log n - Real.log ξ ≤ (K:ℝ)*((K:ℝ)/n)) :
    ∑ w ∈ univ.filter (fun w => ¬ InitialGood A v δ K (initialSet K n w)),
      drawWeight (uniformWeight (Fin n)) w ≤ ξ := by
  classical
  let η := (K:ℝ)/n
  have hn : 0 < n := NeZero.pos n
  have hη : η * Fintype.card (Fin n) = K := by
    dsimp [η]
    simp [Nat.ne_of_gt hn]
  have inc : univ.filter (fun w => ¬ InitialGood A v δ K (initialSet K n w)) ⊆
      badRows A v δ η K := by
    intro w hw
    have hbad := (mem_filter.mp hw).2
    change ¬ ∀ y, feasible A (initialSet K n w) (v+δ) y →
      (univ.filter (fun i => v+3*δ < DTdot y (A i))).card ≤ K at hbad
    push Not at hbad
    obtain ⟨y,hfeas,hcard⟩ := hbad
    apply mem_filter.mpr
    refine ⟨mem_univ _, y, hfeas.1.1, hfeas.1.2, fun t => hfeas.2 (w t) (sampled_mem w t), ?_⟩
    rw [hη]
    exact_mod_cast hcard
  apply (sum_le_sum_of_subset_of_nonneg inc (by
    intro w _ _
    exact prod_nonneg (fun i _ => by dsimp [uniformWeight]; positivity))).trans
  apply row_sampling_lemma A unit v δ η ξ hd hξ (netSize_pos hn hd)
  · simpa using (net_budgets hn hd).2
  · simpa [η] using entropy

#print axioms initial_good_probability
end Paper01.InitialRows
