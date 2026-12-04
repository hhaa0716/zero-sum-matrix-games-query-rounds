import LasVegasActual
import LasVegasRates
import GroupedPathQueries

/-! Expected entry count of the finite grouped Las Vegas run. Every stage
pays the cardinalities of its actual issued batches. On a successful
candidate it pays the union of the sampled rows and columns, and only
a rejected candidate (or an empty inner answer) pays for the whole board. -/
namespace Paper01.Upper.LasVegasEntries
open Finset GroupedParameters StageBudget GroupedPathQueries DenseOuter DenseStage
open ZeroError LasVegasActual MeasureTheory Paper01.SamplingNet
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

def checkWork (k : ℕ) : DenseOuter.State n → ℝ
  | none => 0
  | some b =>
    ∫ ab : (Fin k → Fin n) × (Fin k → Fin n), ((checkBatch ab.1 ab.2).card:ℝ)
      ∂((sampleLaw (mixPMF b.row).toMeasure k).prod (sampleLaw (mixPMF b.col).toMeasure k))

omit [NeZero n] in
theorem checkWork_bound (k : ℕ) (b : DenseOuter.State n) : checkWork k b ≤ 2*(n:ℝ)*k := by
  cases b with
  | none => dsimp [checkWork]; positivity
  | some b =>
    let μ := (sampleLaw (mixPMF b.row).toMeasure k).prod (sampleLaw (mixPMF b.col).toMeasure k)
    calc
      _ ≤ ∫ _ : (Fin k → Fin n) × (Fin k → Fin n), 2*(n:ℝ)*k ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
          (integrable_const _)
        apply Filter.Eventually.of_forall
        intro ab
        have h := checkBatch_card ab.1 ab.2
        simp only [Fintype.card_fin] at h
        calc
          _ ≤ ((k*n+n*k:ℕ):ℝ) := Nat.cast_le.mpr h
          _ = _ := by push_cast; ring
      _ = _ := by simp

def runCharge {X : Type*} {S : ℕ → Type*} [∀ j, Fintype (S j)]
    (weight : (j : ℕ) → X → S j → ℝ) (step : (j : ℕ) → X → S j → X)
    (charge : (j : ℕ) → X → S j → ℝ) (f : X → ℝ) : ℕ → ℕ → X → ℝ
  | 0, _, x => f x
  | k+1, t, x => ∑ a, weight t x a * (charge t x a + runCharge weight step charge f k (t+1) (step t x a))

theorem runCharge_bound {X : Type*} {S : ℕ → Type*} [∀ j, Fintype (S j)]
    (weight : (j : ℕ) → X → S j → ℝ) (step : (j : ℕ) → X → S j → X)
    (charge : (j : ℕ) → X → S j → ℝ) (f g : X → ℝ) (q : ℕ → ℝ) (b C : ℝ)
    (pos : ∀ j x w, 0 ≤ weight j x w) (total : ∀ j x, ∑ w, weight j x w = 1)
    (hstage : ∀ j x w, charge j x w ≤ q j) (hterm : ∀ x, f x ≤ g x*C+b)
    (k t : ℕ) (x : X) :
    runCharge weight step charge f k t x ≤
      expectation weight step g k t x * C + b + ∑ i ∈ range k, q (t+i) := by
  induction k generalizing t x with
  | zero => simpa [runCharge,expectation] using hterm x
  | succ k ih =>
    let later := ∑ i ∈ range k, q ((t+1)+i)
    change ∑ a, weight t x a * _ ≤ _
    calc
      _ ≤ ∑ a, weight t x a * (expectation weight step g k (t+1) (step t x a) * C + (b + later + q t)) := by
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (pos t x a)
        linarith [hstage t x a, ih (t+1) (step t x a)]
      _ = _ := by
        simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,total,one_mul,expectation]
        rw [sum_range_succ']
        simp only [Nat.add_zero]
        have h : (∑ i ∈ range k, q (t+(i+1))) = later := by
          apply sum_congr rfl
          intro i _
          congr 1
          omega
        rw [h]
        ring

def stageEntries (A : Matrix n) (a ξ : ℝ) (j : ℕ) (st : DenseOuter.State n)
    (w : GroupedMain.Choices n a ξ j) : ℝ :=
  match st with
  | none => 0
  | some b => (((stageTrace A a ξ j (mid (some b)) (GroupedMain.base n _ _) w).map card).sum : ℕ)

def expectedEntries (A : Matrix n) (a s : ℝ) (hs : 0<s) : ℝ :=
  let ξ := adjusted n a s
  let k := verifierCount n s
  let hk := (verifier_sample_budget (NeZero.pos n) hs).1
  runCharge (fun j st w => GroupedMain.law A a ξ j (mid st) w)
    (GroupedOuter.step (GroupedMain.reply A a ξ)) (stageEntries A a ξ)
    (fun x => checkWork k x + reject A s k hk x * (n:ℝ)^2)
    (stages (s/2) (by linarith)) 0 (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n)))

theorem expected_entries_bound (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0<a) (ha1 : a<1) (hs : 0<s) (hs1 : s<1) :
    expectedEntries A a s hs ≤ 7 * (DenseSchedule.queryCoefficient (H a) (κ a) * (n:ℝ)^(1+a) *
      (s/2)^(-(7/2:ℝ)) * (Real.log (2*(n:ℝ)/(s/2)))^2) +
      2*(n:ℝ)*verifierCount n s + 1 := by
  let e := s/2
  let ξ := adjusted n a s
  let k := verifierCount n s
  have he : 0<e := by dsimp [e]; linarith
  have he1 : e<1 := by dsimp [e]; linarith
  obtain ⟨hξ,hξ1⟩ := adjusted_range (by omega : 0<n) a hs hs1
  have charge (j : ℕ) (st : DenseOuter.State n) (w : GroupedMain.Choices n a ξ j) :
      stageEntries A a ξ j st w ≤ (DenseSchedule.queryStage n (H a) a (κ a) ξ j:ℝ) := by
    cases st with
    | none => exact Nat.cast_nonneg _
    | some b => exact Nat.cast_le.mpr (stageCount A a ξ hξ hξ1 j (mid (some b)) (GroupedMain.base n _ _) w).2
  have bound : expectedEntries A a s hs ≤ backupRate A a s hs*(n:ℝ)^2 + 2*(n:ℝ)*k +
       ∑ j ∈ range (stages e he), (DenseSchedule.queryStage n (H a) a (κ a) ξ j:ℝ) := by
    simpa only [expectedEntries,backupRate,k,ξ,e,Nat.zero_add] using (runCharge_bound (fun j st w => GroupedMain.law A a ξ j (mid st) w)
      (GroupedOuter.step (GroupedMain.reply A a ξ)) (stageEntries A a ξ)
      (fun x => checkWork k x + reject A s k (verifier_sample_budget (NeZero.pos n) hs).1 x * (n:ℝ)^2)
      (reject A s k (verifier_sample_budget (NeZero.pos n) hs).1)
      (fun j => (DenseSchedule.queryStage n (H a) a (κ a) ξ j:ℝ)) _ _
      (fun j b w => GroupedMain.law_nonneg A a ξ j (mid b) w)
      (fun j b => GroupedMain.law_total A a ξ j (mid b)) charge
      (fun x => by linarith [checkWork_bound (n:=n) k x]) (stages e he) 0
      (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n))))
  have backup := expected_table_charge hn A hA a s ha hs hs1
  have sched := LasVegasRates.total_cost hn ha ha1 he he1
  change _ ≤ _ + 2*(n:ℝ)*k + 1
  change (∑ j ∈ range (stages e he), (DenseSchedule.queryStage n (H a) a (κ a) ξ j:ℝ)) ≤ _ at sched
  dsimp only [e] at sched bound
  linarith only [sched,bound,backup]

/-- An empty candidate goes straight to the full board. Otherwise one batch
reads the empirical supports, followed by a full-board batch only on rejection. -/
def checkTrace (A : Matrix n) (s : ℝ) (st : DenseOuter.State n) {k : ℕ} (hk : 0<k)
    (r c : Fin k → Fin n) : List (Batch n) :=
  match st with
  | none => [univ]
  | some _ => if IntervalSolver.fullGap A (empiricalMix hk r) (empiricalMix hk c) ≤ s
      then [checkBatch r c] else [checkBatch r c, univ]

theorem checkTrace_length (A : Matrix n) (s : ℝ) (st : DenseOuter.State n) {k : ℕ} (hk : 0<k)
    (r c : Fin k → Fin n) : (checkTrace A s st hk r c).length ≤ 2 := by
  cases st with
  | none => simp [checkTrace]
  | some b =>
    by_cases h : IntervalSolver.fullGap A (empiricalMix hk r) (empiricalMix hk c) ≤ s <;> simp [checkTrace,h]

/-- The full-board surcharge is paid precisely on the missing-candidate
branch or on the rejection event used by the probability calculation. -/
theorem checkTrace_entries (A : Matrix n) (s : ℝ) (st : DenseOuter.State n) {k : ℕ} (hk : 0<k)
    (r c : Fin k → Fin n) :
    ((checkTrace A s st hk r c).map card).sum =
      match st with
      | none => n^2
      | some _ => (checkBatch r c).card +
          (if s < IntervalSolver.fullGap A (empiricalMix hk r) (empiricalMix hk c) then n^2 else 0) := by
  cases st with
  | none => simp [checkTrace,pow_two]
  | some b =>
    by_cases h : IntervalSolver.fullGap A (empiricalMix hk r) (empiricalMix hk c) ≤ s
    · simp [checkTrace,h,not_lt.mpr h]
    · simp [checkTrace,h,lt_of_not_ge h,pow_two]

/-- Per-path worst-case batch bound, with the actual verification trace.
Any omitted outer stages only reduce this bound. -/
theorem batch_bound (hn : 1<n) (A : Matrix n) (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1)
    (v : ℕ → ℝ) (w : (j : ℕ) → GroupedMain.Choices n a (adjusted n a s) j)
    (st : DenseOuter.State n) {k : ℕ} (hk : 0<k) (r c : Fin k → Fin n) :
    (↑((∑ j ∈ range (stages (s/2) (by linarith)), (stageTrace A a (adjusted n a s) j (v j)
        (GroupedMain.base n _ _) (w j)).length) + (checkTrace A s st hk r c).length):ℝ) ≤
      GroupedUniformRates.batchFactor a / Real.sqrt (s/2) + 2 := by
  have he : 0<s/2 := by linarith
  have he1 : s/2<1 := by linarith
  have hξ := adjusted_range (by omega : 0<n) a hs hs1
  have hc (j : ℕ) := (stageCount A a (adjusted n a s) hξ.1 hξ.2 j (v j)
      (GroupedMain.base n _ _) (w j)).1
  simp only [hc,Nat.cast_add]
  apply add_le_add _ (Nat.cast_le.mpr (checkTrace_length A s st hk r c))
  simpa only [if_neg (by omega : n≠1)] using (GroupedUniformRates.batch_budget n a (s/2) ha he he1)

#print axioms batch_bound
#print axioms expected_entries_bound
end
end Paper01.Upper.LasVegasEntries
