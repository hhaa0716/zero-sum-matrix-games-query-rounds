import Mathlib.Tactic
import RankCheck.RankOne

/-! A two-line procedure for a nonnegative payoff matrix uniformly close to
an arbitrary real rank-one matrix. All decisions below concern the true matrix. -/
namespace RankCheck.OnePayoff

variable {I J : Type*}

/-- The procedure tests the observed spread between the first maximum and
the second minimum. The lower endpoint of the value certificate is the latter. -/
theorem width_gap_of_rank [Fintype J] {A B : Matrix I J ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hA : ∀ i j, 0 ≤ A i j)
    (herr : ∀ i j, |A i j - B i j| ≤ δ) (hrank : B.rank ≤ 1)
    (o : J) (a : I) (j : J)
    (hmax : ∀ i, A i o ≤ A a o) (hmin : ∀ k, A a j ≤ A a k)
    (i : I) (k : J) :
    A i (if A a o - A a j ≤ 4*δ then o else j) ≤ A a k + 4*δ := by
  split_ifs with hlow
  · linarith [hmax i, hmin k]
  · have dev (u : I) (v : J) := abs_le.mp (herr u v)
    have hu : 3*δ < B a o := by linarith [(dev a o).2, hA a j]
    have hpos : 0 < B a o := by linarith
    have smaller : B i o ≤ B a o + 2*δ := by
      linarith [(dev i o).1, (dev a o).2, hmax i]
    have limited : B a j ≤ B a o := by linarith [(dev a j).1, (dev a o).2]
    have minor := RankCheck.RankOne.rectangle_identity B hrank i a j o
    by_cases hs : 0 ≤ B a j
    · have hb : B i j ≤ B a j + 2*δ := by
        apply (le_of_mul_le_mul_right · hpos)
        nlinarith [mul_nonneg (sub_nonneg.mpr smaller) hs,
          mul_nonneg hδ (sub_nonneg.mpr limited)]
      linarith [(dev i j).2, (dev a j).1, hmin k]
    · have bottom (u : I) (v : J) : -δ ≤ B u v := by
        linarith [(dev u v).2, hA u v]
      have hb : B i j ≤ δ := by
        apply (le_of_mul_le_mul_right · hpos)
        nlinarith [mul_nonneg (show 0 ≤ B i o+δ by linarith [bottom i o]) (by linarith : 0 ≤ -B a j),
          mul_nonneg hδ (show 0 ≤ B a j+δ by linarith [bottom a j]),
          mul_nonneg hδ (show 0 ≤ B a o-δ by linarith)]
      linarith [(dev i j).2, hA a k]

/-- On a fixed payoff grid a certified pure gap smaller than one grid step is
zero. The exact value is the observed payoff at the returned intersection. -/
theorem pure_exact_on_grid {A : I → J → ℝ} (h : ℕ) (hh : 0 < h)
    (grid : ∀ i j, ∃ z : ℤ, (h:ℝ) * A i j = z) (a : I) (c : J) {ε : ℝ}
    (small : (h:ℝ) * ε < 1) (cert : ∀ i k, A i c ≤ A a k + ε) :
    (∀ i, A i c ≤ A a c) ∧ (∀ k, A a c ≤ A a k) := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have exact_gap (i : I) (k : J) : A i c ≤ A a k := by
    obtain ⟨u, hu⟩ := grid i c
    obtain ⟨v, hv⟩ := grid a k
    have hu_lt : (u : ℝ) < v + 1 := by
      have := mul_le_mul_of_nonneg_left (cert i k) hp.le
      nlinarith
    have hz : u < v + 1 := by exact_mod_cast hu_lt
    have hz' : u ≤ v := by omega
    have hz_real : (u : ℝ) ≤ v := by exact_mod_cast hz'
    apply le_of_mul_le_mul_left (a := (h:ℝ)) _ hp
    simpa only [hu,hv] using hz_real
  exact ⟨fun i => exact_gap i c, fun k => exact_gap a k⟩

end RankCheck.OnePayoff
