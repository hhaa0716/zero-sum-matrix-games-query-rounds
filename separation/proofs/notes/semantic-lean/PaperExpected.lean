import M5Budget
import NearExpected
import PaperSuccess
import PaperSizes

/-! Appendix F. A first-read algorithm with its original private probability
space is normalized, then truncated only inside the finite-input averaging
lemma. The joint task uses the joint event throughout the averaging step. -/
namespace Paper01.PaperSix
open MeasureTheory BinaryReduction.WholeWindow Paper01.Adaptive Paper01.PathCollision
open FirstReadNormalForm NearBoards NearAsymptotics Filter
open scoped Classical
noncomputable section

variable {n r R : ℕ} [NeZero n] {s q p : ℝ} {D : InputClass} {t : Task}

/-- Contribution of success on a common simulated transcript. -/
def baseline (r : ℕ) (sizes : ℕ → ℕ) (s : ℝ) : Task → ℝ
  | .gap => 1 / ((1-(r:ℝ)*s) * (sizes (r-1):ℝ))
  | .value | .both => 1/2

/-- The uniform bound per fresh read implies the exact two comparisons
before replacing the terminal term by 1/2. In particular, the comparison
for a value or a joint estimate has no terminal-size requirement. -/
theorem expected_risk (sizes : ℕ → ℕ) (h : Thresholds n r sizes)
    (hrn : r<n) (hr : R ≤ 2*r-1) (hp : 0≤p)
    (ratio : ∀ a < r, (2:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (sep : (r:ℝ)*s < 1) (alg : Review.Manuscript.capped n D t s q R) :
    0 ≤ q ∧ (7/12:ℝ) ≤ baseline r sizes s t + (⌈12*q⌉₊:ℝ)*p := by
  obtain ⟨Ω,m,μ,hμ,first⟩ := (Review.Manuscript.models R).2 alg
  let := m
  let := hμ
  obtain ⟨ask,out,ok⟩ := firstRead_to_original μ first
  have binary (A : ValueQueryModel.MatrixInput n) (hA : NearModel.Binary A) :=
    ok A (binary_allowed D hA)
  have pos : 0 < (r:ℝ) := by exact_mod_cast h.positive
  have separated : 2*(s/2) < 1/(r:ℝ) :=
    (lt_div_iff₀ pos).mpr (by linarith only [sep])
  let I := Bool × NearSimulation.World n
  let F (i : I) := board r sizes i.2.1 i.2.2 i.1
  have hb (i : I) : NearModel.Binary (F i) := NearBoards.binary _ _ _ _ _
  cases t with
  | gap =>
    let G (w : NearSimulation.World n) := board r sizes w.1 w.2 false
    have hg (w : NearSimulation.World n) : NearModel.Binary (G w) :=
      NearBoards.binary _ _ _ _ _
    have bound := NearExpected.transfer μ .gap s q R G hg ⟨ask,out,binary⟩
      (fun B => (B:ℝ)*p + baseline r sizes s .gap)
      (fun B a d => hard_gap r sizes h hrn R B hr s p hp ratio (sub_pos.mpr sep) a d)
    exact ⟨bound.1, bound.2.trans_eq (add_comm ..)⟩
  | value =>
    exact NearExpected.transfer μ .value (s/2) q R F hb ⟨ask,out,binary⟩
      (fun B => 1/2 + (B:ℝ)*p)
      (fun B a d => hard_value r sizes h hrn R B hr (s/2) p hp ratio separated a d)
  | both =>
    have perf (i : I) := binary (F i) (hb i)
    constructor
    · let i : I := Classical.choice inferInstance
      exact (integral_nonneg (fun w =>
        Nat.cast_nonneg (queryCount (ValueQueryModel.observe ask R (F i) w)))).trans (perf i).cost
    · apply RandomTransfer.average_after_capping μ ask (fun i (a : Cell n) => F i a.1 a.2) R
        (fun i w tr => Good (F i) s .both (out w tr)) q
      · exact fun i => (perf i).mcost
      · exact fun i => (perf i).icost
      · exact fun i => (perf i).cost
      · exact fun i => (perf i).mwin
      · exact fun i => (perf i).win
      · intro w
        have hard := hard_value r sizes h hrn R ⌈12*q⌉₊ hr (s/2) p hp ratio separated
          (ask w) (fun tr => (out w tr).1)
        apply le_trans _ hard
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩

theorem expected (sizes : ℕ → ℕ) (h : Thresholds n r sizes)
    (hrn : r<n) (hr : R ≤ 2*r-1) (hp : 0≤p)
    (ratio : ∀ a < r, (2:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (sep : (r:ℝ)*s < 1) (tail : 1/((1-(r:ℝ)*s)*(sizes (r-1):ℝ)) ≤ 1/2)
    (alg : Review.Manuscript.capped n D t s q R) :
    0 ≤ q ∧ (7/12:ℝ) ≤ 1/2 + (⌈12*q⌉₊:ℝ)*p := by
  have bound := expected_risk sizes h hrn hr hp ratio sep alg
  have base : baseline r sizes s t ≤ 1/2 := by
    cases t with
    | value | both => exact le_rfl
    | gap => exact tail
  exact ⟨bound.1, bound.2.trans (add_le_add_left base _)⟩

/-- Finite bound with the actual ceiling thresholds, uniform in the depth.
Only the strategy task needs the condition on the terminal term. -/
theorem sharp_expected (hr : 0 < r) (hn : r < n) (batches : R ≤ 2*r-1)
    (sep : (r:ℝ)*s < 1) (hz : 2 ≤ (n:ℝ)^(1/(r:ℝ)))
    (tail : t = .gap → 2 ≤ (1-(r:ℝ)*s) * (n:ℝ)^(1/(r:ℝ)))
    (alg : Review.Manuscript.capped n D t s q R) :
    (((n:ℝ)-r) * (n:ℝ)^(1/(r:ℝ)) - 48)/576 ≤ q := by
  have bound := expected_risk (size n r) (sharp_sizes hr hn hz) hn batches
    (sharp_probability hn) (sharp_ratio hr hn) sep alg
  have base : baseline r (size n r) s t ≤ 1/2 := by
    cases t with
    | value | both => exact le_rfl
    | gap => exact sharp_tail hr (sub_pos.mpr sep) (tail rfl)
  exact sharp_budget hn bound.1 (bound.2.trans (add_le_add_left base _))

theorem sharp_depth (hr : 0 < r) (hn : 2*r ≤ n) (big : 96 ≤ n)
    (batches : R ≤ 2*r-1) (sep : (r:ℝ)*s < 1) (hz : 2 ≤ (n:ℝ)^(1/(r:ℝ)))
    (tail : t = .gap → 2 ≤ (1-(r:ℝ)*s) * (n:ℝ)^(1/(r:ℝ)))
    (alg : Review.Manuscript.capped n D t s q R) :
    (n:ℝ)^(1+1/(r:ℝ))/2304 ≤ q :=
  sharp_asymptotic hn big hz (sharp_expected hr (by omega) batches sep hz tail alg)

omit [NeZero n] in
theorem sharp_eventual_depth (hr : 0 < r) (sep : (r:ℝ)*s < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (t : Task) (R : ℕ) (q : ℝ),
      R ≤ 2*r-1 → Review.Manuscript.capped n D t s q R →
      (n:ℝ)^(1+1/(r:ℝ))/2304 ≤ q := by
  filter_upwards [sharp_eventually hr (sub_pos.mpr sep)] with n hn
  intro _ D t R q batches alg
  obtain ⟨_,fit,big,hz,tail⟩ := hn
  exact sharp_depth hr fit big batches sep hz (fun _ => tail) alg

#print axioms expected_risk
#print axioms expected
#print axioms sharp_expected
#print axioms sharp_depth
#print axioms sharp_eventual_depth
end
end Paper01.PaperSix
