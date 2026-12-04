import FrontProbe
import FrontStageRandom

/-! One uniform seed suffices for each collection of simultaneous draws.
Only the individual marginals and a union bound are used within the collection. -/
namespace Paper01.FrontProbeRandom

open MeasureTheory Finset Upper Upper.IntervalSolver UniformBlocks
open BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section

instance {n d l : ℕ} : Fintype (Probe n d l) :=
  Fintype.ofEquiv ((Fin d → Fin n) × (Fin d → Fin n) ×
    (Fin l → Fin n) × (Fin l → Fin n))
    ⟨fun w => ⟨w.1,w.2.1,w.2.2.1,w.2.2.2⟩, fun p =>
      (p.smallRows,p.smallCols,p.largeRows,p.largeCols), fun _ => rfl, fun _ => rfl⟩

instance {n k : ℕ} : Fintype (Emp n k) :=
  Fintype.ofEquiv ((Fin k → Fin n) × (Fin k → Fin n))
    ⟨fun w => ⟨w.1,w.2⟩, fun e => (e.rows,e.cols), fun _ => rfl, fun _ => rfl⟩

variable {n : ℕ} [NeZero n]

def probe (d l : ℕ) (x y : Mix (Fin n)) (u : unitInterval) : Probe n d l :=
  ⟨drawBlock d x u, drawBlock d y u, drawBlock l x u, drawBlock l y u⟩

def emp (k : ℕ) (x y : Mix (Fin n)) (u : unitInterval) : Emp n k :=
  ⟨drawBlock k x u, drawBlock k y u⟩

omit [NeZero n] in
def CoverOK {d l : ℕ} (A : Fin n → Fin n → ℝ) (x y : Mix (Fin n))
    (Ds Dl δ : ℝ) (p : Probe n d l) : Prop :=
  DenseTransfer.ColumnCover (fun j i => A i j) (Set.range p.smallRows) (fun i => Ds*x.val i) δ ∧
  DenseTransfer.ColumnCover A (Set.range p.smallCols) (fun j => Ds*y.val j) δ ∧
  DenseTransfer.ColumnCover (fun j i => A i j) (Set.range p.largeRows) (fun i => Dl*x.val i) δ ∧
  DenseTransfer.ColumnCover A (Set.range p.largeCols) (fun j => Dl*y.val j) δ

omit [NeZero n] in
def EmpOK {k : ℕ} (A : Fin n → Fin n → ℝ) (x y : Mix (Fin n))
    (δ : ℝ) (p : Emp n k) : Prop :=
  FrontStageRandom.EmpiricalAccurate (fun j i => A i j) x δ p.rows ∧
  FrontStageRandom.EmpiricalAccurate A y δ p.cols

private theorem draw_fiber (k : ℕ) (x : Mix (Fin n)) (v : Fin k → Fin n) :
    MeasurableSet {u | drawBlock k x u = v} :=
  (drawBlock_spec k x).1 (measurableSet_singleton v)

theorem probe_fiber (d l : ℕ) (x y : Mix (Fin n)) (p : Probe n d l) :
    MeasurableSet {u | probe d l x y u = p} := by
  rcases p with ⟨a,b,c,f⟩
  have eq : {u | probe d l x y u = ⟨a,b,c,f⟩} =
      {u | drawBlock d x u = a} ∩
      ({u | drawBlock d y u = b} ∩
      ({u | drawBlock l x u = c} ∩ {u | drawBlock l y u = f})) := by
    ext u
    simp [probe]
  rw [eq]
  exact (draw_fiber d x a).inter ((draw_fiber d y b).inter
    ((draw_fiber l x c).inter (draw_fiber l y f)))

theorem emp_fiber (k : ℕ) (x y : Mix (Fin n)) (e : Emp n k) :
    MeasurableSet {u | emp k x y u = e} := by
  rcases e with ⟨a,b⟩
  have eq : {u | emp k x y u = ⟨a,b⟩} =
      {u | drawBlock k x u = a} ∩ {u | drawBlock k y u = b} := by
    ext u
    simp [emp]
  rw [eq]
  exact (draw_fiber k x a).inter (draw_fiber k y b)

private theorem failure_event (k : ℕ) (x : Mix (Fin n)) (win : (Fin k → Fin n) → Prop) :
    (volume : Measure unitInterval).real {u | ¬ win (drawBlock k x u)} =
      ColumnSampling.failureMass k x.val win := by
  classical
  let S := univ.filter (fun w => ¬win w)
  have eq : {u | ¬ win (drawBlock k x u)} = drawBlock k x ⁻¹' (S:Set _) := by
    ext u
    simp [S]
  rw [eq, block_event]
  rfl

private theorem two_bad (P Q : unitInterval → Prop) :
    (volume : Measure unitInterval).real {u | ¬ (P u ∧ Q u)} ≤
      volume.real {u | ¬ P u} + volume.real {u | ¬ Q u} := by
  have eq : {u | ¬ (P u ∧ Q u)} = {u | ¬ P u} ∪ {u | ¬ Q u} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  rw [eq]
  exact measureReal_union_le _ _

private theorem one_cover (A : Fin n → Fin n → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc 0 1)
    (x : Mix (Fin n)) (D δ ξ : ℝ) (hD : 0<D) (hδ : 0<δ) (hξ : 0<ξ) :
    let N := ColumnSampling.sampleSize n n D δ ξ
    (volume : Measure unitInterval).real {u | ¬ DenseTransfer.ColumnCover A
      (Set.range (drawBlock N x u)) (fun i => D*x.val i) δ} ≤ ξ := by
  apply le_trans (failure_event _ x (fun w => DenseTransfer.ColumnCover A
    (Set.range w) (fun i => D*x.val i) δ)).le
  let f (N : ℕ) := ColumnSampling.failureMass N x.val
    (fun w => DenseTransfer.ColumnCover A (Set.range w) (fun i => D*x.val i) δ)
  change f (ColumnSampling.sampleSize n n D δ ξ) ≤ ξ
  have h : f (ColumnSampling.sampleSize (Fintype.card (Fin n)) (Fintype.card (Fin n)) D δ ξ) ≤ ξ :=
    ColumnSampling.transfer_cover_failure A unit x.val x.property.1 x.property.2 D δ ξ hD hδ hξ
  rwa [Fintype.card_fin] at h

theorem probe_bad (A : Fin n → Fin n → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc 0 1)
    (x y : Mix (Fin n)) (Ds Dl δ ξ : ℝ) (hs : 0<Ds) (hl : 0<Dl)
    (hδ : 0<δ) (hξ : 0<ξ) :
    let d := ColumnSampling.sampleSize n n Ds δ ξ
    let l := ColumnSampling.sampleSize n n Dl δ ξ
    (volume : Measure unitInterval).real {u | ¬ CoverOK A x y Ds Dl δ (probe d l x y u)} ≤ 4*ξ := by
  dsimp only
  let A' := fun j i => A i j
  have unit' : ∀ j i, A' j i ∈ Set.Icc 0 1 := fun j i => unit i j
  have a := one_cover A' unit' x Ds δ ξ hs hδ hξ
  have b := one_cover A unit y Ds δ ξ hs hδ hξ
  have c := one_cover A' unit' x Dl δ ξ hl hδ hξ
  have f := one_cover A unit y Dl δ ξ hl hδ hξ
  apply (two_bad _ _).trans
  exact (add_le_add a ((two_bad _ _).trans (add_le_add b
    ((two_bad _ _).trans (add_le_add c f))))).trans_eq (by ring)

theorem emp_bad (A : Fin n → Fin n → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc 0 1)
    (x y : Mix (Fin n)) (δ ξ : ℝ) (hδ : 0<δ) (hξ : 0<ξ) (hξ' : ξ<1) :
    let k := DrawCounts.empiricalDraws n δ ξ
    (volume : Measure unitInterval).real {u | ¬ EmpOK A x y δ (emp k x y u)} ≤ 2*ξ := by
  dsimp only
  apply (two_bad _ _).trans
  have a := (failure_event _ x _).le.trans (FrontStageRandom.empirical_failure
    (fun j i => A i j) (fun j i => unit i j) x hδ hξ hξ')
  have b := (failure_event _ y _).le.trans (FrontStageRandom.empirical_failure A unit y hδ hξ hξ')
  exact (add_le_add a b).trans_eq (by ring)

end
end Paper01.FrontProbeRandom
