import UniformTree
import TrialPaths

/-! The joint atom of all decisions made by a finite adaptive sampling
tree, evaluated on its input-independent private tape. -/
namespace Paper01.Upper.UniformTreePath

open MeasureTheory
variable {Z X S : Type*}

def path (sample : ℕ → X → Z → S) (step : ℕ → X → S → X) :
    (k : ℕ) → ℕ → X → (Fin k → Z) → Fin k → S
  | 0, _, _, _, i => Fin.elim0 i
  | k+1, t, x, ω, i =>
    let a := sample t x (ω 0)
    Fin.cons (α := fun _ : Fin (k+1) => S) a
      (path sample step k (t+1) (step t x a) (fun j => ω j.succ)) i

theorem leaf_path (sample : ℕ → X → Z → S) (step : ℕ → X → S → X)
    (k t : ℕ) (x : X) (ω : Fin k → Z) :
    TrialPaths.leaf step t x (path sample step k t x ω) = UniformTree.run sample step k t x ω := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    simpa only [TrialPaths.leaf, path, Fin.cons_zero, Fin.cons_succ, UniformTree.run] using
      ih (t+1) (step t x (sample t x (ω 0))) (fun j => ω j.succ)

theorem path_law [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (weight : ℕ → X → S → ℝ) (sample : ℕ → X → Z → S) (step : ℕ → X → S → X)
    (atomMeas : ∀ t x a, MeasurableSet {z | sample t x z = a})
    (atomLaw : ∀ t x a, P.real {z | sample t x z = a} = weight t x a)
    (k t : ℕ) (x : X) (w : Fin k → S) :
    MeasurableSet {ω | path sample step k t x ω = w} ∧
      (Measure.pi (fun _ : Fin k => P)).real {ω | path sample step k t x ω = w} =
        TrialPaths.pathWeight weight step t x w := by
  classical
  induction k generalizing t x with
  | zero =>
    have he : ∀ ω, path sample step 0 t x ω = w := fun _ => Subsingleton.elim _ _
    simp [he, TrialPaths.pathWeight]
  | succ k ih =>
    let a := w 0
    let w' (i : Fin k) := w i.succ
    let head : Set Z := {z | sample t x z = a}
    let tail : Set (Fin k → Z) := {u | path sample step k (t+1) (step t x a) u = w'}
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Z) 0
    have split_apply (ω : Fin (k+1) → Z) :
        split ω = (ω 0, fun j : Fin k => ω j.succ) := by
      apply Prod.ext
      · rfl
      · funext j
        change ω ((0 : Fin (k+1)).succAbove j) = ω j.succ
        simp
    have hset : {ω | path sample step (k+1) t x ω = w} = split ⁻¹' (head ×ˢ tail) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, split_apply, Set.mem_prod, head, tail]
      constructor
      · intro h
        have h0 := congrFun h 0
        simp only [path, Fin.cons_zero] at h0
        refine ⟨h0, ?_⟩
        funext j
        have hj := congrFun h j.succ
        simpa only [path, Fin.cons_succ, h0, w', a] using hj
      · rintro ⟨h0, htail⟩
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa only [path, Fin.cons_zero] using h0
        · simpa only [path, Fin.cons_succ, h0, w'] using congrFun htail i
    have ht := ih (t+1) (step t x a) w'
    have hm : MeasurableSet (head ×ˢ tail) := (atomMeas t x a).prod ht.1
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) 0
    rw [hset]
    refine ⟨split.measurable hm, ?_⟩
    change ((Measure.pi (fun _ : Fin (k+1) => P)) (split ⁻¹' (head ×ˢ tail))).toReal =
      weight t x a * TrialPaths.pathWeight weight step (t+1) (step t x a) w'
    rw [hp.measure_preimage hm.nullMeasurableSet, Measure.prod_prod, ENNReal.toReal_mul]
    exact congrArg₂ (· * ·) (atomLaw t x a) ht.2

#print axioms path_law
end Paper01.Upper.UniformTreePath
