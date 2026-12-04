import SearchQueryModel

/-! Constant-cost normalization of an adaptive private-tape solver. One
additional batch is enough: fill the unused part of the public budget with
repeated reads of one cell. The output ignores exactly this final batch.
Section 8 charges repeated requests individually. -/
namespace Paper01.Upper.CostPadding
open Paper01.Adaptive MeasureTheory

variable {Pos Entry Result Ω : Type*}

/-- The padded rule is a function of the ordinary query transcript. -/
def paddedRule (dummy : Pos) (T Q : ℕ) (ask : Rule Pos Entry) : Rule Pos Entry :=
  fun t h => if t = T then List.replicate (Q - queryCount h) dummy else ask t h

def paddedOut (out : Transcript Pos Entry → Result) (h : Transcript Pos Entry) : Result :=
  out h.tail

theorem prefix_eq (dummy : Pos) (T Q : ℕ) (ask : Rule Pos Entry)
    (oracle : ℕ → Pos → Entry) (t : ℕ) (ht : t ≤ T) :
    run (paddedRule dummy T Q ask) oracle t = run ask oracle t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, paddedRule, if_neg (by omega : t ≠ T), ih (by omega : t ≤ T)]

@[simp] theorem padded_output (dummy : Pos) (T Q : ℕ) (ask : Rule Pos Entry)
    (oracle : ℕ → Pos → Entry) (out : Transcript Pos Entry → Result) :
    paddedOut out (run (paddedRule dummy T Q ask) oracle (T+1)) = out (run ask oracle T) := by
  simp only [paddedOut, run, List.tail_cons, prefix_eq dummy T Q ask oracle T le_rfl]

theorem exact_cost (dummy : Pos) (T Q : ℕ) (ask : Rule Pos Entry)
    (oracle : ℕ → Pos → Entry) (h : queryCount (run ask oracle T) ≤ Q) :
    queryCount (run (paddedRule dummy T Q ask) oracle (T+1)) = Q := by
  rw [queryCount_succ, prefix_eq dummy T Q ask oracle T le_rfl]
  simp [paddedRule, Nat.sub_add_cancel h]

/-- Even if measurability of the original cost has not been established,
the padded cost is pointwise the same constant on the whole tape space. -/
theorem tape_cost [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (dummy : Pos) (T Q : ℕ) (ask : Ω → Rule Pos Entry) (oracle : ℕ → Pos → Entry)
    (h : ∀ w, queryCount (run (ask w) oracle T) ≤ Q) :
    let cost := fun w => queryCount (run (paddedRule dummy T Q (ask w)) oracle (T+1))
    Measurable cost ∧ Integrable (fun w => (cost w : ℝ)) μ ∧ (∫ w, (cost w : ℝ) ∂μ) = Q := by
  intro cost
  have eq : cost = fun _ : Ω => Q := funext fun w => exact_cost dummy T Q (ask w) oracle (h w)
  rw [eq]
  exact ⟨measurable_const,integrable_const _,by simp⟩

open Paper01.PathCollision Paper01.ValueQueryModel Paper01.SearchLower HiddenPath.Search

/-- To instantiate the estimation model one needs the actual estimation
success event for the original outputs. The padded decoder gives exactly
that same event, pointwise on the tape. -/
theorem valueGuarantee [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (dummy : Cell n) (T Q : ℕ) (s : ℝ) (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (cost : ∀ A, legal A → ∀ w, queryCount (observe ask T A w) ≤ Q)
    (win : ∀ A, legal A → ∀ v : ℚ, HiddenPath.HasValue A v →
      MeasurableSet {w | |out w (observe ask T A w) - (v:ℝ)| ≤ s} ∧
      (2/3:ℝ) ≤ μ.real {w | |out w (observe ask T A w) - (v:ℝ)| ≤ s}) :
    ValueGuarantee μ (fun w => paddedRule dummy T Q (ask w)) (fun w => paddedOut (out w))
      (T+1) s (Q:ℝ) := by
  let facts (A : MatrixInput n) (hA : legal A) :=
    tape_cost μ dummy T Q ask (fun _ p => A p.1 p.2) (cost A hA)
  refine ⟨fun A hA => (facts A hA).1, fun A hA => (facts A hA).2.1,
    fun A hA => (facts A hA).2.2.le, ?_, ?_⟩
  · intro A ha v hv
    simpa only [observe,padded_output] using (win A ha v hv).1
  · intro A ha v hv
    simpa only [observe,padded_output] using (win A ha v hv).2

/-- Both regret inequalities are the success event used in this bridge.
Measurability of that event is expressly part of the input to the lemma. -/
theorem searchGuarantee [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (dummy : Cell n) (T Q : ℕ) (s : ℝ) (ask : Ω → Rule (Cell n) ℚ)
    (row col : Ω → RowOutput n)
    (cost : ∀ A, legal A → ∀ w, queryCount (observe ask T A w) ≤ Q)
    (win : ∀ A, legal A →
      let event := {w | OrdinaryNash (fun i j => (A i j : ℝ)) (row w (observe ask T A w))
        (col w (observe ask T A w)) s}
      MeasurableSet event ∧ (2/3:ℝ) ≤ μ.real event) :
    Paper01.SearchQueryModel.SearchGuarantee μ (fun w => paddedRule dummy T Q (ask w))
      (fun w => paddedOut (row w)) (fun w => paddedOut (col w)) (T+1) s (Q:ℝ) := by
  let facts (A : MatrixInput n) (hA : legal A) :=
    tape_cost μ dummy T Q ask (fun _ p => A p.1 p.2) (cost A hA)
  refine ⟨fun A hA => (facts A hA).1, fun A hA => (facts A hA).2.1,
    fun A hA => (facts A hA).2.2.le, ?_, ?_⟩
  · intro A ha
    simpa only [observe,padded_output] using (win A ha).1
  · intro A ha
    simpa only [observe,padded_output] using (win A ha).2

#print axioms tape_cost
#print axioms valueGuarantee
#print axioms searchGuarantee
end Paper01.Upper.CostPadding

