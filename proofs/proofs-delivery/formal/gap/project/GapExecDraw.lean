import FrontHistPolicy
import UniformTriple

/-! The opposite-side pool must remain independent after conditioning on the
past. Four fresh uniforms draw both pool sizes on each side. A further two
uniforms draw the complete lines after the local solution is known. -/
namespace Paper01.GapExecDraw
open MeasureTheory BinaryReduction.FrontTwoBatch Upper Upper.IntervalSolver
open scoped Classical
noncomputable section

abbrev PairSeed := unitInterval × unitInterval
abbrev pairLaw : Measure PairSeed := (volume : Measure unitInterval).prod volume
abbrev FirstSeed := PairSeed × PairSeed
abbrev firstLaw : Measure FirstSeed := pairLaw.prod pairLaw
abbrev Seed := FirstSeed × PairSeed
abbrev law : Measure Seed := firstLaw.prod pairLaw

private theorem product_atom {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : Set X) (V : Set Y) (hu : MeasurableSet U) (hv : MeasurableSet V) :
    MeasurableSet (U ×ˢ V) ∧ (μ.prod ν).real (U ×ˢ V) = μ.real U * ν.real V :=
  ⟨hu.prod hv, by simp [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]⟩

variable {n d l k : ℕ} [NeZero n]

def probe (d l : ℕ) (x y : Mix (Fin n)) (u : FirstSeed) : Probe n d l :=
  ⟨UniformBlocks.drawBlock d x u.1.1, UniformBlocks.drawBlock d y u.2.1,
    UniformBlocks.drawBlock l x u.1.2, UniformBlocks.drawBlock l y u.2.2⟩

def emp (k : ℕ) (x y : Mix (Fin n)) (u : PairSeed) : Emp n k :=
  ⟨UniformBlocks.drawBlock k x u.1, UniformBlocks.drawBlock k y u.2⟩

def sideWeight (x : Mix (Fin n)) (a : Fin d → Fin n) (b : Fin l → Fin n) : ℝ :=
  SamplingHit.drawWeight x.val a * SamplingHit.drawWeight x.val b

def probeWeight (x y : Mix (Fin n)) (p : Probe n d l) : ℝ :=
  sideWeight x p.smallRows p.largeRows * sideWeight y p.smallCols p.largeCols

def empWeight (x y : Mix (Fin n)) (e : Emp n k) : ℝ :=
  SamplingHit.drawWeight x.val e.rows * SamplingHit.drawWeight y.val e.cols

private theorem block_fiber (k : ℕ) (x : Mix (Fin n)) (a : Fin k → Fin n) :
    MeasurableSet {u | UniformBlocks.drawBlock k x u = a} :=
  (UniformBlocks.drawBlock_spec k x).1 (measurableSet_singleton a)

private theorem side_atom (x : Mix (Fin n)) (a : Fin d → Fin n) (b : Fin l → Fin n) :
    let s : Set PairSeed := {u | UniformBlocks.drawBlock d x u.1 = a ∧
                                      UniformBlocks.drawBlock l x u.2 = b}
    MeasurableSet s ∧ pairLaw.real s = sideWeight x a b := by
  have h := product_atom (volume : Measure unitInterval) volume
    _ _ (block_fiber d x a) (block_fiber l x b)
  have eq : {u : PairSeed | UniformBlocks.drawBlock d x u.1 = a ∧
      UniformBlocks.drawBlock l x u.2 = b} =
      {u | UniformBlocks.drawBlock d x u = a} ×ˢ
      {u | UniformBlocks.drawBlock l x u = b} := by ext u; rfl
  dsimp only
  rw [eq]
  exact ⟨h.1,h.2.trans (congrArg₂ (·*·) (UniformTriple.block_atom x a)
    (UniformTriple.block_atom x b))⟩

theorem probe_atom (x y : Mix (Fin n)) (p : Probe n d l) :
    MeasurableSet {u | probe d l x y u = p} ∧
      firstLaw.real {u | probe d l x y u = p} = probeWeight x y p := by
  obtain ⟨rm,hr⟩ := side_atom x p.smallRows p.largeRows
  obtain ⟨cm,cw⟩ := side_atom y p.smallCols p.largeCols
  have q := product_atom pairLaw pairLaw _ _ rm cm
  have eq : {u | probe d l x y u = p} =
      {u : PairSeed | UniformBlocks.drawBlock d x u.1 = p.smallRows ∧
        UniformBlocks.drawBlock l x u.2 = p.largeRows} ×ˢ
      {u : PairSeed | UniformBlocks.drawBlock d y u.1 = p.smallCols ∧
        UniformBlocks.drawBlock l y u.2 = p.largeCols} := by
    apply Set.ext
    intro u
    change probe d l x y u = p ↔
      (UniformBlocks.drawBlock d x u.1.1 = p.smallRows ∧ UniformBlocks.drawBlock l x u.1.2 = p.largeRows) ∧
      (UniformBlocks.drawBlock d y u.2.1 = p.smallCols ∧ UniformBlocks.drawBlock l y u.2.2 = p.largeCols)
    cases p
    simp only [probe, Probe.mk.injEq]
    tauto
  rw [eq]
  exact ⟨q.1,q.2.trans (congrArg₂ (·*·) hr cw)⟩

theorem emp_atom (x y : Mix (Fin n)) (e : Emp n k) :
    MeasurableSet {u | emp k x y u = e} ∧ pairLaw.real {u | emp k x y u = e} = empWeight x y e := by
  have q := product_atom (volume : Measure unitInterval) volume
    _ _ (block_fiber k x e.rows) (block_fiber k y e.cols)
  have eq : {u | emp k x y u = e} =
      {u | UniformBlocks.drawBlock k x u = e.rows} ×ˢ
      {u | UniformBlocks.drawBlock k y u = e.cols} := by
    apply Set.ext
    intro u
    change emp k x y u = e ↔ UniformBlocks.drawBlock k x u.1 = e.rows ∧
      UniformBlocks.drawBlock k y u.2 = e.cols
    cases e
    simp only [emp,Emp.mk.injEq]
  rw [eq]
  exact ⟨q.1,q.2.trans (congrArg₂ (·*·) (UniformTriple.block_atom x e.rows)
    (UniformTriple.block_atom y e.cols))⟩

def both (x y : Mix (Fin n)) (xy : Probe n d l → Mix (Fin n) × Mix (Fin n))
    (z : Seed) : Probe n d l × Emp n k :=
  let p := probe d l x y z.1
  (p, emp k (xy p).1 (xy p).2 z.2)

/-- The empirical law is conditional on the realized pool. The two pools
have independent product weights and so do the empirical draws. -/
theorem both_atom (x y : Mix (Fin n)) (xy : Probe n d l → Mix (Fin n) × Mix (Fin n))
    (p : Probe n d l) (e : Emp n k) :
    MeasurableSet {z | both x y xy z = (p,e)} ∧
      law.real {z | both x y xy z = (p,e)} =
        probeWeight x y p * empWeight (xy p).1 (xy p).2 e := by
  have h := probe_atom x y p
  have h' := emp_atom (xy p).1 (xy p).2 e
  have q := product_atom firstLaw pairLaw _ _ h.1 h'.1
  have eq : {z | both x y xy z = (p,e)} =
      {u | probe d l x y u = p} ×ˢ {u | emp k (xy p).1 (xy p).2 u = e} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_prod,both,Prod.mk.injEq]
    exact ⟨fun a => ⟨a.1,by simpa only [a.1] using a.2⟩,
      fun a => ⟨a.1,by simpa only [a.1] using a.2⟩⟩
  rw [eq]
  exact ⟨q.1,q.2.trans (by rw [h.2,h'.2])⟩

#print axioms both_atom
end
end Paper01.GapExecDraw
