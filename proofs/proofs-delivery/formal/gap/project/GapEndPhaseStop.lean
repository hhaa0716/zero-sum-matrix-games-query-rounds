import GapEndPhase

/-! Risk of exhausting a real finite pool before a true phase exit. A
weight contraction, a final global step, and the mth accepted sample
each end the risk calculation immediately. -/
namespace Paper01.GapEndPhase
open Finset
noncomputable section
variable {S I : Type*} [Fintype I]

def stalled (wt : S → I → ℝ) (next : S → I → S) (hit : S → I → Bool)
    (stop : S → Bool) (m : ℕ) : ℕ → S → ℕ → ℝ
  | 0, s, k => if stop s || decide (m ≤ k) then 0 else 1
  | b+1, s, k => if stop s || decide (m ≤ k) then 0 else
      ∑ i, wt s i*stalled wt next hit stop m b (next s i) (k+if hit s i then 1 else 0)

private theorem short_nonneg (wt : S → I → ℝ) (next : S → I → S)
    (hit : S → I → Bool) (m : ℕ) (hn : ∀ s i, 0 ≤ wt s i) (b k : ℕ) (s : S) :
    0 ≤ short wt next hit m b s k := by
  induction b generalizing s k with
  | zero => simp only [short]; split <;> norm_num
  | succ b ih => exact sum_nonneg fun i _ => mul_nonneg (hn _ _) (ih _ _)

private theorem stalled_le (wt : S → I → ℝ) (next : S → I → S)
    (hit : S → I → Bool) (stop : S → Bool) (m : ℕ) (hn : ∀ s i, 0 ≤ wt s i)
    (b k : ℕ) (s : S) :
    stalled wt next hit stop m b s k ≤
      short wt next (fun s i => stop s || hit s i) m b s k := by
  induction b generalizing s k with
  | zero =>
    by_cases hk : m ≤ k
    · simp only [short, if_neg (not_lt.mpr hk), stalled, hk, decide_true, Bool.or_true,
        if_true, le_refl]
    · have hlt : k < m := by omega
      simp only [short, if_pos hlt, stalled]
      split <;> norm_num
  | succ b ih =>
    cases h : stop s
    · by_cases hk : m≤k
      · simp only [stalled, h, hk, decide_true, Bool.false_or, if_true]
        exact short_nonneg _ _ _ _ hn _ _ _
      · simp only [stalled, short, h, hk, decide_false, Bool.false_or, Bool.false_eq_true, if_false]
        exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _ _) (hn _ _))
    · simp only [stalled, h, Bool.true_or, if_true]
      exact short_nonneg _ _ _ _ hn _ _ _

theorem stopped_exhaustion (wt : S → I → ℝ) (next : S → I → S)
    (hit : S → I → Bool) (stop : S → Bool)
    (m B : ℕ) {F : ℝ} (hF : 1 ≤ F)
    (hn : ∀ s i, 0 ≤ wt s i) (hsum : ∀ s, ∑ i, wt s i = 1)
    (hcap : ∀ s, stop s = false → 1/F ≤ ∑ i, if hit s i then wt s i else 0)
    (hlen : 4*F*m ≤ B) (s : S) :
    stalled wt next hit stop m B s 0 ≤ Real.exp (-(m:ℝ)) := by
  apply (stalled_le wt next hit stop m hn B 0 s).trans
  apply exhaustion _ _ _ _ _ hF hn hsum _ hlen
  intro z
  cases hz : stop z
  · simpa [hz] using hcap z hz
  · simpa [hz,hsum] using (div_le_one (show 0 < F by linarith)).2 hF

end
end Paper01.GapEndPhase
