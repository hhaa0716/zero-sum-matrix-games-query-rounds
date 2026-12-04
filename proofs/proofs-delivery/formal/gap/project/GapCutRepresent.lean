import FrontCover
import Mathlib.Tactic

/-! Assemble a finite sequence of sampled, mass-preserving shell fits. The
test class may be infinite (for example all local opponent strategies). -/
namespace Paper01.GapCutRepresent
open Finset Upper.DenseTransfer FrontCover
open scoped Classical
noncomputable section

variable {I J : Type*} [Fintype J]

def clipped (q cap : J → ℝ) (j : J) := min (q j) (cap j)

def shell (q : J → ℝ) (cap : ℕ → J → ℝ) (i : ℕ) (j : J) :=
  clipped q (cap (i+1)) j - clipped q (cap i) j

omit [Fintype J] in
private theorem telescopes (q : J → ℝ) (cap : ℕ → J → ℝ) (i : ℕ) (j : J) :
    ∑ a ∈ range i, shell q cap a j = clipped q (cap i) j - clipped q (cap 0) j := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, ih]; unfold shell; ring

private theorem nested_accum (g : ℕ → J → ℝ) (T : ℕ) (f : J → ℝ) :
    dot (fun j => ∑ a ∈ range T, g a j) f = ∑ a ∈ range T, dot (g a) f := by
  unfold dot
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype J] in
private theorem rest_eq (q cap : J → ℝ) (j : J) :
    q j - clipped q cap j = max (q j - cap j) 0 := by
  unfold clipped
  rcases le_total (q j) (cap j) with h | h
  · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- `cap 0` is zero. The fit in round `a` lives in the cumulative pool at
level `a+1`. At every level the assembled probability vector leaks at most
the original clipped tail, while its error on each test is at most the sum
of the individual shell errors. -/
theorem assemble (A : I → J → ℝ) (q : J → ℝ) (T : ℕ)
    (cap : ℕ → J → ℝ) (pool : ℕ → Set J) (δ : ℕ → ℝ)
    (hq : Simplex q) (zero : ∀ j, cap 0 j = 0)
    (capMono : ∀ j, Monotone (fun i => cap i j)) (poolMono : Monotone pool)
    (covers : ∀ t < T, ColumnCover A (pool (t+1)) (cap (t+1)) (δ t)) :
    ∃ z : J → ℝ, Simplex z ∧ (∀ t ≤ T, outside z (pool t) ≤ tailMass q (cap t)) ∧
      ∀ v, |dot z (A v) - dot q (A v)| ≤ ∑ a ∈ range T, δ a := by
  classical
  let u := shell q cap
  have cn (i : ℕ) (j : J) : 0 ≤ cap i j := by
    rw [←zero j]; exact capMono j (Nat.zero_le i)
  have at_zero (j : J) : clipped q (cap 0) j = 0 := by
    simp only [clipped, zero j, min_eq_right (hq.1 j)]
  have un (i : ℕ) (j : J) : 0 ≤ u i j :=
    sub_nonneg.mpr (min_le_min_left _ (capMono j (Nat.le_succ i)))
  have ul (i : ℕ) (j : J) : u i j ≤ clipped q (cap (i+1)) j :=
    sub_le_self _ (le_min (hq.1 j) (cn i j))
  have us (t : ℕ) (j : J) : ∑ a ∈ range t, u a j = clipped q (cap t) j := by
    simpa only [u,at_zero,sub_zero] using telescopes q cap t j
  have fits (a : ℕ) : ∃ w : J → ℝ, a < T →
      (∀ j, 0 ≤ w j) ∧ (∀ j, j ∉ pool (a+1) → w j = 0) ∧
      (∑ j, w j) = ∑ j, u a j ∧ ∀ i, |dot w (A i) - dot (u a) (A i)| ≤ δ a := by
    by_cases ha : a < T
    · obtain ⟨w,hw⟩ := covers a ha (u a)
        (fun j => ⟨un a j, (ul a j).trans (min_le_right ..)⟩)
        ((sum_le_sum (fun j _ => (ul a j).trans (min_le_left ..))).trans hq.2.le)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨q, fun h => (ha h).elim⟩
  choose w hw using fits
  let rem (j : J) := q j - clipped q (cap T) j
  have nr (j : J) : 0 ≤ rem j := sub_nonneg.mpr (min_le_left _ _)
  let z (j : J) := (∑ a ∈ range T, w a j) + rem j
  have hmass (t : ℕ) (ht : t ≤ T) :
      (∑ j, ∑ a ∈ range t, w a j) = ∑ j, clipped q (cap t) j := by
    rw [sum_comm]
    calc
      _ = ∑ a ∈ range t, ∑ j, u a j := sum_congr rfl
        (fun a ha => (hw a ((mem_range.mp ha).trans_le ht)).2.2.1)
      _ = _ := by rw [sum_comm]; simp only [us]
  have zsum : ∑ j, z j = 1 := by
    simp only [z,sum_add_distrib,hmass T le_rfl,rem,sum_sub_distrib,hq.2]; ring
  have znn (j : J) : 0 ≤ z j := add_nonneg (sum_nonneg (fun a ha =>
    (hw a (mem_range.mp ha)).1 j)) (nr j)
  refine ⟨z, ⟨znn,zsum⟩, ?_, ?_⟩
  · intro t ht
    let early (j : J) := ∑ a ∈ range t, w a j
    have less (j : J) : early j ≤ z j := by
      apply le_trans ?_ (le_add_of_nonneg_right (nr j))
      exact sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun a ha _ =>
        (hw a (mem_range.mp ha)).1 j)
    have off (j : J) (hj : j ∉ pool t) : early j = 0 := by
      apply sum_eq_zero
      intro a ha
      exact (hw a ((mem_range.mp ha).trans_le ht)).2.1 j (fun h =>
        hj (poolMono (Nat.succ_le_of_lt (mem_range.mp ha)) h))
    calc
      outside z (pool t) = ∑ j ∈ univ.filter (fun j => j ∉ pool t), (z j - early j) := by
        unfold outside
        apply sum_congr rfl
        intro j hj
        rw [off j (mem_filter.mp hj).2,sub_zero]
      _ ≤ ∑ j, (z j - early j) := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun j _ _ => sub_nonneg.mpr (less j))
      _ = tailMass q (cap t) := by
        simp only [early, sum_sub_distrib, zsum, hmass t ht, tailMass, ←rest_eq,
          sum_sub_distrib, hq.2]
  · intro i
    have orig (j : J) : (∑ a ∈ range T, u a j) + rem j = q j := by
      rw [us]; unfold rem; ring
    have qdot : dot q (A i) = (∑ a ∈ range T, dot (u a) (A i)) + dot rem (A i) := by
      rw [←nested_accum, ←dot_add_weights]; simp only [orig]
    have eq : dot z (A i) - dot q (A i) =
        ∑ a ∈ range T, (dot (w a) (A i) - dot (u a) (A i)) := by
      rw [qdot,sum_sub_distrib]
      change dot (fun j => (∑ a ∈ range T, w a j) + rem j) _ - _ = _
      rw [dot_add_weights,nested_accum]; ring
    rw [eq]
    exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum (fun a ha =>
      (hw a (mem_range.mp ha)).2.2.2 i))

#print axioms assemble
end
end Paper01.GapCutRepresent
