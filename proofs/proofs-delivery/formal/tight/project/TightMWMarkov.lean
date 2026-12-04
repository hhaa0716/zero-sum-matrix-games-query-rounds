import TightMWBasic
import TightMWScalar

/-! Terminal-event bounds for the actual finite recursion defining ideal MW.
The pointwise hypotheses only concern histories of the final length. -/
namespace Paper01.TightMWMarkov
open Paper01.TightMW
open Finset
variable {n : ℕ}
noncomputable section

theorem ev_mul_le_of_length [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η)
    (f g : Hist n → ℝ) (k : ℝ) (T : ℕ) (h : Hist n)
    (hfg : ∀ z : Hist n, z.length = h.length + T → f z * k ≤ g z) :
    ev A η T h f * k ≤ ev A η T h g := by
  induction T generalizing h with
  | zero => exact hfg h (by simp)
  | succ t ih =>
    simp only [ev, step, Finset.sum_mul, mul_assoc]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (rowP_pos A he h i).le
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (colP_pos A he h j).le
    apply ih
    intro z hz
    apply hfg
    simp only [List.length_cons] at hz
    omega

theorem ev_add_eq_one_of_length [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η)
    (f g : Hist n → ℝ) (T : ℕ) (h : Hist n)
    (hfg : ∀ z : Hist n, z.length = h.length + T → f z + g z = 1) :
    ev A η T h f + ev A η T h g = 1 := by
  induction T generalizing h with
  | zero => exact hfg h (by simp)
  | succ t ih =>
    simp only [ev, step, ← Finset.sum_add_distrib, ← mul_add]
    have hprob (i j : Fin n) :
        ev A η t ((i,j)::h) f + ev A η t ((i,j)::h) g = 1 := by
      apply ih
      intro z hz
      apply hfg
      simp only [List.length_cons] at hz
      omega
    simp only [hprob, mul_one, colP_sum A he, rowP_sum A he]

/-- The ideal probability of a large terminal gap from a bound on its
potential on bad tapes, and a mean bound on all tapes. -/
theorem bad_mass [NeZero n] (A : Board n) {s η : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hη : η = s/8) (T : ℕ) (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ (T:ℝ))
    (bad : Hist n → Prop) [DecidablePred bad]
    (hterm : ∀ z : Hist n, z.length = T → bad z →
      (1+η)^((1+s)*(T:ℝ)) ≤ phi A η z)
    (hmean : ev A η T [] (phi A η) ≤ (n:ℝ)^2*(1+η/2)^(2*T)) :
    ev A η T [] (fun z => if bad z then 1 else 0) ≤ 1/12 := by
  have he : 0 ≤ η := by rw [hη]; positivity
  apply TightMWScalar.bad_mass n T (Nat.pos_of_ne_zero (NeZero.ne n)) hs hs1 hη ht
  refine (ev_mul_le_of_length A he _ _ _ T [] ?_).trans hmean
  intro z hz
  by_cases h : bad z
  · simpa [h] using hterm z (by simpa using hz) h
  · simpa [h,phi] using mul_nonneg (ws_pos A he z).le (zs_pos A he z).le

#print axioms ev_mul_le_of_length
#print axioms ev_add_eq_one_of_length
#print axioms bad_mass
end
end Paper01.TightMWMarkov
