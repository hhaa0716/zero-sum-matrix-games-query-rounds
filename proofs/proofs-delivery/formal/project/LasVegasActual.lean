import GroupedMain
import ZeroErrorSampling

/-! The §5 zero-error verifier attached to the actual grouped inner solver.
The inner target is s/2 and its per-event allocation is reduced by (2n)⁻³.
The two new empirical distributions are sampled at the terminal state, after
the solver has already chosen its candidate. -/
namespace Paper01.Upper.LasVegasActual
open Finset DenseOuter DenseStage DenseStageAnswer GroupedParameters StageBudget
open ZeroError IntervalSolver MeasureTheory Paper01.SamplingNet
open scoped Classical
noncomputable section

def zeta (n : ℕ) : ℝ := 1/(2*(n:ℝ))^3
def adjusted (n : ℕ) (a s : ℝ) := allowance a (s/2) * zeta n
def verifierCount (n : ℕ) (s : ℝ) : ℕ := ⌈32*Real.log (2*(n:ℝ))/s^2⌉₊

theorem zeta_range {n : ℕ} (hn : 0 < n) : 0 < zeta n ∧ zeta n ≤ 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hb : 1 ≤ 2*(n:ℝ) := by linarith
  have hc : 1 ≤ (2*(n:ℝ))^3 := one_le_pow₀ hb
  exact ⟨by unfold zeta; positivity, (div_le_one (by positivity)).2 hc⟩

theorem adjusted_range {n : ℕ} (hn : 0 < n) (a : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < adjusted n a s ∧ adjusted n a s < 1 := by
  obtain ⟨h₁,h₂⟩ := allowance_range a (show 0 < s/2 by linarith) (by linarith)
  obtain ⟨hz,hz'⟩ := zeta_range hn
  exact ⟨mul_pos h₁ hz, (mul_le_of_le_one_right h₁.le hz').trans_lt h₂⟩

variable {n : ℕ} [NeZero n]

def risk (A : Matrix n) (a s : ℝ) (hs : 0 < s) : ℝ :=
  GroupedOuter.failure A (s/2) (by linarith)
    (GroupedMain.law A a (adjusted n a s)) (GroupedMain.reply A a (adjusted n a s))
    (GroupedMain.initial n) (GroupedMain.initial n)

theorem inner_reliable (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hs1 : s < 1) : risk A a s hs ≤ zeta n := by
  let ξ := adjusted n a s
  have h := adjusted_range (by omega : 0<n) a hs hs1
  have he : 0 < s/2 := by linarith
  have he1 : s/2 < 1 := by linarith
  have hz := (zeta_range (by omega : 0<n)).1
  calc
    risk A a s hs ≤ ∑ j ∈ range (stages (s/2) he), (steps a (tolerance j):ℝ)*((H a:ℝ)+3)*ξ := by
      apply VaryingTree.first_failure (good := valid A) _ _
        (fun j b w => GroupedMain.law_nonneg A a _ j (mid b) w)
        (fun j b => GroupedMain.law_total A a _ j (mid b)) _ _ _
        (fun j _ => mul_nonneg (by positivity) h.1.le)
      · intro j hj st sound
        cases st with
        | none => contradiction
        | some b =>
          apply le_trans _ (GroupedMain.stage_failure hn A hA a ξ ha h.1 h.2 j (mid (some b)))
          apply sum_le_sum_of_subset_of_nonneg
          · intro w hw
            apply mem_filter.mpr
            exact ⟨mem_univ _,fun validReply => (mem_filter.mp hw).2 (update_valid sound validReply)⟩
          · exact fun w _ _ => GroupedMain.law_nonneg A a ξ _ _ w
      · intro st hst
        cases st with
        | none => contradiction
        | some b => exact not_not_intro (IntervalSolver.output_guarantee hst.1
            (hst.2.trans_le (stopped he)))
      · exact ⟨IntervalSolver.sound_initial hA _ _, by simp [IntervalSolver.width,IntervalSolver.initial,StageBudget.width]⟩
    _ = (∑ j ∈ range (stages (s/2) he),
           (steps a (tolerance j):ℝ)*((H a:ℝ)+3)*allowance a (s/2)) * zeta n := by
      simp only [ξ,adjusted, Finset.sum_mul, mul_assoc]
    _ ≤ (1/6 : ℝ) * zeta n := mul_le_mul_of_nonneg_right (failure_sum ha he he1) hz.le
    _ ≤ _ := by linarith

/-- Expected terminal cost under the finite, stage-dependent law. -/
def expectation {X : Type*} {S : ℕ → Type*} [∀ j, Fintype (S j)]
    (weight : (j : ℕ) → X → S j → ℝ) (step : (j : ℕ) → X → S j → X)
    (f : X → ℝ) : ℕ → ℕ → X → ℝ
  | 0, _, x => f x
  | k+1, t, x => ∑ a, weight t x a * expectation weight step f k (t+1) (step t x a)

theorem expectation_bound {X : Type*} {S : ℕ → Type*} [∀ j, Fintype (S j)]
    (weight : (j : ℕ) → X → S j → ℝ) (step : (j : ℕ) → X → S j → X)
    (pos : ∀ t x a, 0 ≤ weight t x a) (total : ∀ t x, ∑ a, weight t x a = 1)
    (f : X → ℝ) (bad : X → Prop) (b : ℝ) (hb : ∀ x, f x ≤ (if bad x then 1 else 0)+b)
    (k t : ℕ) (x : X) :
    expectation weight step f k t x ≤ VaryingTree.probability weight step bad k t x + b := by
  induction k generalizing t x with
  | zero => exact hb x
  | succ k ih =>
    calc
      _ ≤ ∑ a, weight t x a * (VaryingTree.probability weight step bad k (t+1) (step t x a)+b) :=
        sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ih _ _) (pos t x a))
      _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,total,one_mul,VaryingTree.probability]

def reject (A : Matrix n) (s : ℝ) (k : ℕ) (hk : 0 < k) : DenseOuter.State n → ℝ
  | none => 1
  | some b =>
    ((sampleLaw (mixPMF b.row).toMeasure k).prod (sampleLaw (mixPMF b.col).toMeasure k)).real
      {ab | s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2)}

def output (A : Matrix n) (s : ℝ) (k : ℕ) (hk : 0 < k) (b : DenseOuter.State n)
    (r c : Fin k → Fin n) : IntervalSolver.State (Fin n) (Fin n) :=
  verify A s (b.map (fun _ => (empiricalMix hk r, empiricalMix hk c)))

theorem always_correct (A : Matrix n) (s : ℝ) (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k)
    (b : DenseOuter.State n) (r c : Fin k → Fin n) :
    let ans := output A s k hk b r c
    fullGap A ans.row ans.col ≤ s ∧ |midpoint ans - gameValue A| ≤ s/2 :=
  verify_always_correct A s hs _

def backupRate (A : Matrix n) (a s : ℝ) (hs : 0 < s) : ℝ :=
  let ξ := adjusted n a s
  let hk := (verifier_sample_budget (NeZero.pos n) hs).1
  expectation (fun j b w => GroupedMain.law A a ξ j (mid b) w)
    (GroupedOuter.step (GroupedMain.reply A a ξ)) (reject A s (verifierCount n s) hk)
    (stages (s/2) (by linarith)) 0 (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n)))

/-- Integrates the empirical verifier over the *actual* inner solver,
including both its reported failures and inaccurate terminal candidates. -/
theorem expected_table_charge (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hs1 : s < 1) :
    backupRate A a s hs * (n:ℝ)^2 ≤ 1 := by
  let z := zeta n
  have hz : 0 < z := (zeta_range (by omega : 0<n)).1
  let k := verifierCount n s
  obtain ⟨hk,hbudget⟩ := verifier_sample_budget (by omega : 0<n) hs
  have nodeBound (b : DenseOuter.State n) :
      reject A s k hk b ≤ (if unsuccessful A (s/2) b then 1 else 0) + 2*z := by
    cases b with
    | none => simp [reject,unsuccessful]; positivity
    | some b =>
      by_cases bad : unsuccessful A (s/2) (some b)
      · simp only [bad, if_true]
        have hu : reject A s k hk (some b) ≤ 1 := by
          exact measureReal_le_one
        linarith
      · simp only [bad, if_false, zero_add]
        have gi : fullGap A b.row b.col ≤ s/2 := (Classical.not_not.mp bad).1
        exact backup_conditional hk A hA b.row b.col s z hs.le hz gi
          (by simpa only [Fintype.card_fin,z,zeta] using hbudget) (by simpa only [Fintype.card_fin,z,zeta] using hbudget)
  have bound : backupRate A a s hs ≤ risk A a s hs + 2*z :=
    expectation_bound _ _ (fun j b w => GroupedMain.law_nonneg A a _ j (mid b) w)
      (fun j b => GroupedMain.law_total A a _ j (mid b)) _ (unsuccessful A (s/2)) (2*z) nodeBound _ _ _
  have hr := inner_reliable hn A hA a s ha hs hs1
  have r : backupRate A a s hs ≤ 3*z := by linarith
  exact (mul_le_mul_of_nonneg_right r (sq_nonneg _)).trans (backup_surcharge (by omega : 0<n))

#print axioms inner_reliable
#print axioms always_correct
#print axioms expected_table_charge
end
end Paper01.Upper.LasVegasActual
