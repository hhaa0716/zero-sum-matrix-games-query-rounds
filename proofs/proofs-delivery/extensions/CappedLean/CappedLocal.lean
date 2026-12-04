import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Appendix F.8.  Finite multiscale representation of a new centre and
the deterministic cost of an inconclusive, well-represented update. -/
namespace Capped.Local
open Finset
noncomputable section

variable {I : Type*} [Fintype I]

def clip (q : I → ℝ) (cap : ℕ → I → ℝ) (k : ℕ) (i : I) : ℝ :=
  min (q i) (cap k i)

def piece (q : I → ℝ) (cap : ℕ → I → ℝ) : ℕ → I → ℝ
  | 0, i => clip q cap 0 i
  | k+1, i => clip q cap (k+1) i - clip q cap k i

def tail (q : I → ℝ) (cap : ℕ → I → ℝ) (k : ℕ) (i : I) : ℝ :=
  max (q i - cap k i) 0

def mass (q : I → ℝ) : ℝ := ∑ i, q i

omit [Fintype I] in
theorem pieces_sum (q : I → ℝ) (cap : ℕ → I → ℝ) (k : ℕ) (i : I) :
    ∑ j ∈ range (k+1), piece q cap j i = clip q cap k i := by
  induction k with
  | zero => simp [piece]
  | succ k ih => rw [sum_range_succ, ih, piece]; ring

omit [Fintype I] in
theorem clip_tail (q : I → ℝ) (cap : ℕ → I → ℝ) (k : ℕ) (i : I) :
    clip q cap k i + tail q cap k i = q i := by
  unfold clip tail
  by_cases h : q i ≤ cap k i
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    ring

omit [Fintype I] in
theorem piece_bounds {q : I → ℝ} {cap : ℕ → I → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hc : ∀ k i, 0 ≤ cap k i)
    (hm : ∀ i, Monotone (fun k => cap k i)) (k : ℕ) (i : I) :
    0 ≤ piece q cap k i ∧ piece q cap k i ≤ cap k i := by
  cases k with
  | zero => exact ⟨le_min (hq i) (hc 0 i), min_le_right _ _⟩
  | succ j =>
    change 0 ≤ min _ _ - min _ _ ∧ min _ _ - min _ _ ≤ _
    exact ⟨sub_nonneg.mpr (min_le_min_left _ (hm i (Nat.le_succ j))),
      (sub_le_self _ (le_min (hq i) (hc j i))).trans (min_le_right _ _)⟩

def compose (q : I → ℝ) (cap rep : ℕ → I → ℝ) (H : ℕ) (i : I) : ℝ :=
  (∑ j ∈ range (H+1), rep j i) + tail q cap H i

theorem compose_mass (q : I → ℝ) (cap rep : ℕ → I → ℝ) (H : ℕ)
    (h : ∀ j, j ≤ H → mass (rep j) = mass (piece q cap j)) :
    mass (compose q cap rep H) = mass q := by
  unfold mass compose
  rw [sum_add_distrib, sum_comm]
  calc
    _ = (∑ j ∈ range (H+1), ∑ i, piece q cap j i) + ∑ i, tail q cap H i := by
      congr 1
      exact sum_congr rfl (fun j hj => h j (by simpa using hj))
    _ = _ := by
      rw [sum_comm, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by rw [pieces_sum, clip_tail])

/-- After replacing each layer by *any* representative of the same mass,
the suffix after layer k equals exactly the clipped mass of the true centre. -/
theorem suffix_mass (q : I → ℝ) (cap rep : ℕ → I → ℝ) {k H : ℕ} (hk : k ≤ H)
    (h : ∀ j, j ≤ H → mass (rep j) = mass (piece q cap j)) :
    (∑ j ∈ range (H-k), mass (rep (k+1+j))) + mass (tail q cap H) =
      mass (tail q cap k) := by
  have hind : k+1+(H-k) = H+1 := by omega
  have split (i : I) :
      clip q cap k i + ∑ j ∈ range (H-k), piece q cap (k+1+j) i =
        clip q cap H i := by
    have aux := sum_range_add (fun j => piece q cap j i) (k+1) (H-k)
    rw [hind, pieces_sum, pieces_sum] at aux
    exact aux.symm
  calc
    _ = (∑ j ∈ range (H-k), mass (piece q cap (k+1+j))) + mass (tail q cap H) := by
      congr 1
      apply sum_congr rfl
      intro j hj
      exact h _ (by have := mem_range.mp hj; omega)
    _ = _ := by
      unfold mass
      rw [sum_comm, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by linarith [split i, clip_tail q cap H i, clip_tail q cap k i])

def test (p f : I → ℝ) : ℝ := ∑ i, p i * f i

/-- Errors of the individual layers add uniformly in the test payoff.
The original residual is used on both sides, even if it has positive mass. -/
theorem compose_error {q : I → ℝ} {cap rep : ℕ → I → ℝ} (H : ℕ)
    (f : I → ℝ) (err : ℕ → ℝ)
    (h : ∀ j, j ≤ H → |test (piece q cap j) f - test (rep j) f| ≤ err j) :
    |test q f - test (compose q cap rep H) f| ≤ ∑ j ∈ range (H+1), err j := by
  have expand (i : I) : q i =
      (∑ j ∈ range (H+1), piece q cap j i) + tail q cap H i := by
    rw [pieces_sum, clip_tail]
  have eqn : test q f - test (compose q cap rep H) f =
      ∑ j ∈ range (H+1), (test (piece q cap j) f - test (rep j) f) := by
    unfold test compose
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_lhs => lhs; lhs; rw [expand i]
    simp [add_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [eqn]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun j hj => h j (by simpa using hj)))

/-- A single choice of representatives lies in the empirical multiscale
local set and is good on every test simultaneously.  The one-layer
representation premise is uniform in its input mass and its test class. -/
theorem certified_representation {q : I → ℝ} (H : ℕ)
    (cap emp : ℕ → I → ℝ) (b err : ℕ → ℝ) (tests : Set (I → ℝ))
    (hq : ∀ i, 0 ≤ q i) (hmass : mass q = 1)
    (hc : ∀ j i, 0 ≤ cap j i) (inc : ∀ i, Monotone (fun j => cap j i))
    (ht : ∀ j ≤ H, mass (tail q cap j) ≤ b j)
    (hr : ∀ j ≤ H, ∀ u : I → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ cap j i) →
      mass u ≤ 1 → ∃ v : I → ℝ,
        (∀ i, 0 ≤ v i ∧ v i ≤ emp j i) ∧ mass v = mass u ∧
        ∀ f ∈ tests, |test u f - test v f| ≤ err j) :
    ∃ rep : ℕ → I → ℝ,
      (∀ j ≤ H, ∀ i, 0 ≤ rep j i ∧ rep j i ≤ emp j i) ∧
      (∀ i, 0 ≤ compose q cap rep H i) ∧ mass (compose q cap rep H) = 1 ∧
      (∀ j ≤ H, (∑ k ∈ range (H-j), mass (rep (j+1+k))) + mass (tail q cap H) ≤ b j) ∧
      ∀ f ∈ tests, |test q f - test (compose q cap rep H) f| ≤ ∑ j ∈ range (H+1), err j := by
  classical
  have low (j : ℕ) (i : I) : piece q cap j i ≤ q i := by
    cases j with
    | zero => exact min_le_left _ _
    | succ k =>
      exact (sub_le_self _ (le_min (hq i) (hc k i))).trans (min_le_left _ _)
  have select (j : ℕ) : ∃ v : I → ℝ, j ≤ H →
      (∀ i, 0 ≤ v i ∧ v i ≤ emp j i) ∧ mass v = mass (piece q cap j) ∧
        ∀ f ∈ tests, |test (piece q cap j) f - test v f| ≤ err j := by
    by_cases hj : j ≤ H
    · obtain ⟨v,hv⟩ := hr j hj _ (piece_bounds hq hc inc j)
          ((sum_le_sum (fun i _ => low j i)).trans_eq hmass)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose rep hp using select
  have hm j hj := (hp j hj).2.1
  refine ⟨rep, fun j hj => (hp j hj).1, ?_, (compose_mass q cap rep H hm).trans hmass, ?_, ?_⟩
  · intro i
    exact add_nonneg (sum_nonneg (fun j hj => ((hp j (by simpa using hj)).1 i).1))
      (le_max_right _ _)
  · intro j hj
    exact (suffix_mass q cap rep hj hm).le.trans (ht j hj)
  · intro f hf
    exact compose_error H f err (fun j hj => (hp j hj).2.2 f hf)

/-- Positive rival cuts around the same threshold force the second-batch
estimation errors to be large. P is the true payoff, Z the zero-fill payoff,
and (r,c) a saddle of the latter on the local action sets. -/
theorem cut_separation {R C : Type*} (P Z : R → C → ℝ)
    (newR repR r : R) (newC repC c : C) (u η eR eC er ec z : ℝ)
    (rCut : u + η ≤ P newR c + eC) (cCut : P r newC - eR ≤ u - η)
    (rRep : |P newR c - P repR c| ≤ er) (cRep : |P r newC - P r repC| ≤ ec)
    (rFill : |P repR c - Z repR c| ≤ z) (cFill : |P r repC - Z r repC| ≤ z)
    (rowOpt : Z repR c ≤ Z r c) (colOpt : Z r c ≤ Z r repC)
    (acc : er + ec + 2*z ≤ η) : η ≤ eR + eC := by
  linarith [(abs_le.mp rRep).2, (abs_le.mp cRep).1,
    (abs_le.mp rFill).2, (abs_le.mp cFill).1]

#print axioms suffix_mass
#print axioms compose_error
#print axioms certified_representation
#print axioms cut_separation
end
end Capped.Local
