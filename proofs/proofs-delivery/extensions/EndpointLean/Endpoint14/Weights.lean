import HiddenPathValues

namespace Endpoint14.Weights

open HiddenPath

/-- The pushforward of a finite rational mixed strategy under any map,
including a many-to-one identification of actions. -/
noncomputable def push {K I : Type} [Fintype K] [Fintype I]
    (p : Strategy K) (f : K → I) : Strategy I := by
  classical
  refine ⟨fun i => ∑ k, if f k = i then p.weight k else 0, ?_, ?_⟩
  · intro i
    exact Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [p.nonneg])
  · rw [Finset.sum_comm]
    simpa using p.total

theorem payoff_push {K I : Type} [Fintype K] [Fintype I]
    (p : Strategy K) (f : K → I) (z : I → ℚ) :
    payoff (push p f) z = payoff p (fun k => z (f k)) := by
  classical
  simp only [push, payoff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- A lower and upper unnormalized payoff bound suffice for a complete
saddle-value certificate when the row and column weight totals coincide. -/
def normalize {I : Type} [Fintype I] (w : I → ℚ) (nonneg : ∀ i, 0 ≤ w i)
    (W : ℚ) (pos : 0 < W) (total : ∑ i, w i = W) : Strategy I where
  weight i := w i / W
  nonneg i := div_nonneg (nonneg i) pos.le
  total := by rw [← Finset.sum_div, total]; exact div_self pos.ne'

theorem payoff_normalize {I : Type} [Fintype I] (w : I → ℚ) (nonneg : ∀ i, 0 ≤ w i)
    (W : ℚ) (pos : 0 < W) (total : ∑ i, w i = W) (z : I → ℚ) :
    payoff (normalize w nonneg W pos total) z = (∑ i, w i * z i) / W := by
  unfold payoff
  simp [normalize, div_mul_eq_mul_div, ← Finset.sum_div]

theorem certificate_of_raw_bounds {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℚ) (r : I → ℚ) (c : J → ℚ) (rnon : ∀ i, 0 ≤ r i)
    (cnon : ∀ j, 0 ≤ c j) (W t : ℚ) (pos : 0 < W)
    (rW : ∑ i, r i = W) (cW : ∑ j, c j = W)
    (low : ∀ j, t ≤ ∑ i, r i * A i j) (high : ∀ i, (∑ j, c j * A i j) ≤ t) :
    HasValue A (t/W) := by
  refine ⟨normalize r rnon W pos rW, normalize c cnon W pos cW, ?_, ?_⟩
  · intro j
    rw [payoff_normalize]
    exact div_le_div_of_nonneg_right (low j) pos.le
  · intro i
    rw [payoff_normalize]
    exact div_le_div_of_nonneg_right (high i) pos.le

end Endpoint14.Weights
