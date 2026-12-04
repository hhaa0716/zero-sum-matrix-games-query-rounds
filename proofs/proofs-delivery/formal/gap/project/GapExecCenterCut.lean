import GapExecCenterPath
import GapCut

/-! Instantiate the observed-cut certificate with the centers selected by the
actual records. The remaining inputs are a representation event and a scalar
empirical-error event, with no posterior or potential-budget hypothesis. -/
noncomputable section
open scoped BigOperators
open Finset
namespace Paper01.GapExecCenter
open Upper Upper.IntervalSolver
variable {n T : ℕ} [NeZero n]

def excess (p q : Mix (Fin n)) (u : ℝ) :=
  ∑ i, max (q.val i - Real.exp u * p.val i) 0

omit [NeZero n] in
theorem tail_progress {B : ℝ} {p q : Mix (Fin n)}
    (hs : ∀ i, p.val i = 0 → q.val i = 0) {u : ℝ} (hu : 2 ≤ u)
    (ht : B/u < excess p q u) : B/2 ≤ GapNoise.divergence q.val p.val := by
  have hd := tail_le_divergence p q hs (by linarith : 1 ≤ u)
  change (u-1)*excess p q u ≤ _ at hd
  have h0 : 0 ≤ excess p q u := sum_nonneg (fun i _ => le_max_right _ _)
  have hBu := (div_lt_iff₀ (by linarith : 0 < u)).mp ht
  nlinarith [mul_nonneg (show 0 ≤ u-2 by linarith) h0]

omit [NeZero n] in
theorem div_nonneg {p q : Mix (Fin n)} (hs : ∀ i, p.val i = 0 → q.val i = 0) :
    0 ≤ GapNoise.divergence q.val p.val := by
  simpa only [sub_self,zero_mul] using tail_le_divergence p q hs (u:=1) le_rfl

theorem raw_prefix_mem (s : ℕ → Fin n → ℝ) (b : ℝ) (final : (raw s T b).Nonempty)
    (t : Fin T) : (center s (t.val+1) b).val ∈ raw s (t.val+1) b := by
  apply (feasible_spec ?_).1
  obtain ⟨q,hq⟩ := final
  exact ⟨q,hq.1,fun j hj => hq.2 j (range_mono t.isLt hj)⟩

theorem center_certificate {A : Fin n → Fin n → ℝ} (h : FrontHistory.Hist n)
    {v e δ bs bl B : ℝ} (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (obs : FrontHistory.Observed A h T) (hB : 0 < B) (he : 0 < e)
    (err : 2*δ + 4*bs*bl ≤ e) (S : Fin T → GapCut.Stage A bs bl)
    {ι : Type*} (level : ι → ℝ) (hlev : ∀ i, 2 ≤ level i)
    (rep : ∀ t : Fin T,
      (∀ i, excess (xCenter h t.val (v+e)) (xCenter h (t.val+1) (v+e)) (level i)
        ≤ B/level i) →
      (∀ i, excess (yCenter h t.val (v-e)) (yCenter h (t.val+1) (v-e)) (level i)
        ≤ B/level i) →
      GapCut.Represents (S t) (xCenter h (t.val+1) (v+e)).val
        (yCenter h (t.val+1) (v-e)).val δ)
    (small : (∑ t : Fin T, GapCut.noise (S t) (xCenter h (t.val+1) (v+e)).val
          (h.xs t.val).val (yCenter h (t.val+1) (v-e)).val (h.ys t.val).val) +
          (2*e/B)*(2*Real.log (n:ℝ)) < T*e) :
    FrontGrid.Good A v e (FrontHistory.output h T v e) := by
  classical
  let x t := xCenter h t (v+e)
  let y t := yCenter h t (v-e)
  let cost (t : Fin T) := GapNoise.divergence (x (t.val+1)).val (x t.val).val +
    GapNoise.divergence (y (t.val+1)).val (y t.val).val
  have xh (t : ℕ) : Charges x t := next_estimates _ t _
  have yh (t : ℕ) : Charges y t := next_estimates _ t _
  have xn (t : ℕ) := div_nonneg (xh t).1
  have yn (t : ℕ) := div_nonneg (yh t).1
  apply GapCut.certificate hA obs hB he err S cost (fun t => add_nonneg (xn _) (yn _))
  intro hx hy
  refine ⟨(fun t => (x (t.val+1)).val), (fun t => (y (t.val+1)).val),
    raw_prefix_mem _ _ hx, raw_prefix_mem _ _ hy, ?_, ?_⟩
  · intro t
    by_cases xr : ∀ i, excess (x t.val) (x (t.val+1)) (level i) ≤ B / level i
    · by_cases yr : ∀ i, excess (y t.val) (y (t.val+1)) (level i) ≤ B / level i
      · exact Or.inl (rep t xr yr)
      · push Not at yr
        obtain ⟨i,hi⟩ := yr
        exact Or.inr ((tail_progress (yh _).1 (hlev i) hi).trans
          (le_add_of_nonneg_left (xn _)))
    · push Not at xr
      obtain ⟨i,hi⟩ := xr
      exact Or.inr ((tail_progress (xh _).1 (hlev i) hi).trans
        (le_add_of_nonneg_right (yn _)))
  · have xc := charge_sum x T (fun t _ => xh t)
    have yc := charge_sum y T (fun t _ => yh t)
    have cap : ∑ t : Fin T, cost t ≤ 2*Real.log (n:ℝ) := by
      simp only [cost,sum_add_distrib]
      simp only [← Fin.sum_univ_eq_sum_range] at xc yc
      linarith
    exact lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2*e/B))) small

#print axioms center_certificate
end Paper01.GapExecCenter
