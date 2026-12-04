import GapMaskRandomMain
import GapMaskSchedule

/-! Instantiation for the concrete tier widths, tail masses, and both
sample arrays used in the inverse-logarithmic estimator. -/
namespace Paper01.GapMaskRandomTier
open MeasureTheory Finset BinaryReduction.FrontTwoBatch FrontHistLocal
open GapTierFirst GapTierPhysical GapTierParams GapExecSolver GapMaskRandomMain
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n] {eps K : ℝ} {Ω : Type*} [MeasurableSpace Ω]

def freeColumns (z : Pool eps K n) : Finset (Fin n) :=
  (univ.image z.smallCols) ∪ (univ.image z.largeCols)

omit [NeZero n] in
theorem free_count (z : Pool eps K n) :
    (freeColumns z).card ≤ ds eps K n 0 + extra eps K n := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · simpa using (card_image_le (s:=univ) (f:=z.smallCols))
  · change (univ.image z.largeCols).card ≤ GapExecLayout.total (sizes eps K n)
    simpa only [card_univ,Fintype.card_fin] using
      (card_image_le (s:=univ) (f:=z.largeCols))

def problem (p : Numbers eps K n) (z : Ω → Pool eps K n)
    (ask : Ω → Board n → List (Cell n))
    (out : Ω → Board n → List (Cell n × ℚ) → ℝ) :
    LocalProblem Ω n (H eps n) where
  P ω := cumulative (assignment eps K n) (z ω).smallRows (z ω).largeRows
  Q ω := cumulative (assignment eps K n) (z ω).smallCols (z ω).largeCols
  b := tail eps n
  pm _ := prefix_mono ..
  qm _ := prefix_mono ..
  pn _ := ⟨_,Or.inl ⟨⟨0,p.sizes_pos 0⟩,rfl⟩⟩
  qn _ := ⟨_,Or.inl ⟨⟨0,p.sizes_pos 0⟩,rfl⟩⟩
  bn := tails_nonneg p
  free ω := freeColumns (z ω)
  ask := ask
  out := out

/-- All sampled columns of every layer, with every matrix entry on
each such column, are exposed before selecting the sole paid batch. -/
theorem first_pool (p : Numbers eps K n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → Pool eps K n) (ask : Ω → Board n → List (Cell n))
    (out : Ω → Board n → List (Cell n × ℚ) → ℝ)
    (mr : Measurable (fun ω => (z ω).smallRows))
    (first_uniform : μ.map (fun ω => (z ω).smallRows) =
      (volume : Measure unitInterval).map (GapMaskOccupancy.pool n (ds eps K n 0)))
    (wide : 16 ≤ ds eps K n 0) (budget_space : 16*(ds eps K n 0 + extra eps K n) ≤ n)
    (η q : ℝ) (precision : η ≤ 1/(2*GapTierCost.x n))
    (correct : ∀ A, Binary A → MeasurableSet (good (problem p z ask out) A η) ∧
        (2/3:ℝ) ≤ μ.real (good (problem p z ask out) A η))
    (paid : ∀ ω, (GapMaskRandomRead.charged (freeColumns (z ω)) (ask ω) : ℝ) ≤ q) :
    (n:ℝ) * ds eps K n 0 / 256 ≤ q := by
  obtain ⟨bn,b1,all⟩ := GapMaskSchedule.schedule_caps p
  apply iid_single μ (problem p z ask out) (ds eps K n 0) wide (by omega)
    (fun ω => (z ω).smallRows) mr first_uniform (fun ω k => Or.inl ⟨k,rfl⟩)
    _ η q bn b1 all _ correct _ paid
  · have hx : 0 < GapTierCost.x n := by linarith [p.x_one]
    have h := (le_div_iff₀ (show 0 < 2*GapTierCost.x n by positivity)).mp precision
    apply (lt_div_iff₀ hx).mpr
    linarith
  · intro ω
    exact (Nat.mul_le_mul_left _ (free_count (z ω))).trans budget_space

#print axioms first_pool
end
end Paper01.GapMaskRandomTier
