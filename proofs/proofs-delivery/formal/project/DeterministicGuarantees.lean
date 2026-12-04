import OutputMatch

/-! Embedding deterministic joint algorithms into the exact private-randomness
interfaces of the lower bound. Prefixes are stored newest first: empty
padding is removed before invoking either output function. -/
namespace Paper01.Upper.DeterministicGuarantees
open MeasureTheory HiddenPath.Search Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.SearchQueryModel IntervalSolver

variable {C V : Type*}

def pad (T : ℕ) (rule : Rule C V) : Rule C V :=
  fun t tr => if t < T then rule t tr else []

private theorem before (T : ℕ) (rule : Rule C V) (oracle : ℕ → C → V) (t : ℕ)
    (ht : t ≤ T) : run (pad T rule) oracle t = run rule oracle t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Paper01.Adaptive.run, pad, if_pos (show t < T by omega), ih (by omega)]

private theorem after (T : ℕ) (rule : Rule C V) (oracle : ℕ → C → V) (k : ℕ) :
    run (pad T rule) oracle (T+k) = List.replicate k [] ++ run rule oracle T := by
  induction k with
  | zero => simp [before]
  | succ k ih =>
    let tr := Paper01.Adaptive.run (pad T rule) oracle (T+k)
    change ((pad T rule (T+k) tr).map (fun c => (c,oracle (T+k) c))) :: tr =
      List.replicate (k+1) [] ++ Paper01.Adaptive.run rule oracle T
    have stop : pad T rule (T+k) tr = [] := by
      unfold pad
      exact if_neg (by omega)
    rw [stop, List.map_nil, List.replicate_succ, List.cons_append]
    exact congrArg (List.cons []) ih

private theorem empty_cost (k : ℕ) (tr : Transcript C V) :
    queryCount (List.replicate k [] ++ tr) = queryCount tr := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [List.replicate_succ, List.cons_append, queryCount,
      List.length_nil, Nat.zero_add] using ih

theorem padded_record {T B : ℕ} (rule : Rule C V) (oracle : ℕ → C → V) (hTB : T ≤ B) :
    (run (pad T rule) oracle B).drop (B-T) = run rule oracle T ∧
    queryCount (run (pad T rule) oracle B) = queryCount (run rule oracle T) := by
  have h := after T rule oracle (B-T)
  rw [show T+(B-T) = B by omega] at h
  rw [h, empty_cost]
  simp

/-- Both original lower-bound guarantees use one common padded rule and the
same tape. The tape distribution may be arbitrary because the rule needs
no randomness. The assumptions concern only the actual fixed-time run. -/
theorem to_guarantees {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n T B : ℕ} [Nonempty (Fin n)] {s q : ℝ}
    (hs : 0 ≤ s) (hTB : T ≤ B) (rule : Rule (Cell n) ℚ)
    (row col : Transcript (Cell n) ℚ → Mix (Fin n))
    (estimate : Transcript (Cell n) ℚ → ℝ)
    (valid : ∀ A : MatrixInput n, legal A →
      let tr := run rule (fun _ ij => A ij.1 ij.2) T
      let Ar := fun i j => (A i j : ℝ)
      fullGap Ar (row tr) (col tr) ≤ s ∧ |estimate tr - gameValue Ar| ≤ s/2 ∧
        (queryCount tr : ℝ) ≤ q) :
    ∃ (ask : Ω → Rule (Cell n) ℚ) (x y : Ω → RowOutput n)
      (out : Ω → Transcript (Cell n) ℚ → ℝ),
      SearchGuarantee μ ask x y B s q ∧ ValueGuarantee μ ask out B s q := by
  let ask : Ω → Rule (Cell n) ℚ := fun _ => pad T rule
  let x : Ω → RowOutput n := fun _ tr => OutputMatch.lowerModelStrategy (row (tr.drop (B-T)))
  let y : Ω → RowOutput n := fun _ tr => OutputMatch.lowerModelStrategy (col (tr.drop (B-T)))
  let out : Ω → Transcript (Cell n) ℚ → ℝ := fun _ tr => estimate (tr.drop (B-T))
  let orig (A : MatrixInput n) := run rule (fun _ ij => A ij.1 ij.2) T
  have drop (A : MatrixInput n) (w : Ω) : (observe ask B A w).drop (B-T) = orig A :=
    (padded_record rule (fun _ ij => A ij.1 ij.2) hTB).1
  have eqcost (A : MatrixInput n) :
      (fun w => (queryCount (observe ask B A w) : ℝ)) = fun _ : Ω => (queryCount (orig A) : ℝ) :=
    funext fun _ => congrArg Nat.cast (padded_record rule (fun _ ij => A ij.1 ij.2) hTB).2
  have eCost (A : MatrixInput n) (hA : legal A) :
      (∫ w, (queryCount (observe ask B A w) : ℝ) ∂μ) ≤ q := by
    rw [eqcost]
    simpa using (valid A hA).2.2
  have iCost (A : MatrixInput n) :
      Integrable (fun w => (queryCount (observe ask B A w) : ℝ)) μ := by
    rw [eqcost]
    exact integrable_const _
  have mCost (A : MatrixInput n) :
      Measurable (fun w => queryCount (observe ask B A w)) := by
    change Measurable (fun _ : Ω => queryCount
      (Paper01.Adaptive.run (pad T rule) (fun _ ij => A ij.1 ij.2) B))
    exact measurable_const
  have searchSet (A : MatrixInput n) (hA : legal A) :
      {w | OrdinaryNash (fun i j => (A i j:ℝ)) (x w (observe ask B A w))
        (y w (observe ask B A w)) s} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    change OrdinaryNash _ (OutputMatch.lowerModelStrategy (row _))
      (OutputMatch.lowerModelStrategy (col _)) _
    rw [drop]
    exact OutputMatch.fullGap_implies_ordinary _ _ _ _ (valid A hA).1
  have valueSet (A : MatrixInput n) (hA : legal A) (v : ℚ) (hv : HiddenPath.HasValue A v) :
      {w | |out w (observe ask B A w) - (v:ℝ)| ≤ s} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    change |estimate _ - (v:ℝ)| ≤ s
    rw [drop, ← OutputMatch.certified_value hv]
    have h := (valid A hA).2.1
    exact h.trans (by linarith)
  refine ⟨ask, x, y, out, ?_, ?_⟩
  · refine ⟨fun A _ => mCost A, fun A _ => iCost A, eCost,
      fun A hA => ?_, fun A hA => ?_⟩
    · rw [searchSet A hA]; exact MeasurableSet.univ
    · rw [searchSet A hA, probReal_univ]; norm_num
  · refine ⟨fun A _ => mCost A, fun A _ => iCost A, eCost,
      fun A hA v hv => ?_, fun A hA v hv => ?_⟩
    · rw [valueSet A hA v hv]; exact MeasurableSet.univ
    · rw [valueSet A hA v hv, probReal_univ]; norm_num

#print axioms to_guarantees
end Paper01.Upper.DeterministicGuarantees
