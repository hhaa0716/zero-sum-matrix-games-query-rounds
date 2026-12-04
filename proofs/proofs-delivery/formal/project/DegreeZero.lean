import DegreeTwoExecutor
import RealPromise
import IntervalSolver
import Mathlib.Data.Finset.Max

/-! In the absence of exceptional entries, one fixed cross determines the
entire rational table. Its extreme entries also give pure optimal actions. -/
namespace Paper01.Upper.DegreeZero
open Finset Paper01.Adaptive IntervalSolver
open scoped Classical

private theorem cross_identity {n : ℕ} (A : Baseline.Matrix n)
    (promise : Baseline.RealSparse A 0) (r i j : Fin n) :
    A i j = A i r + A r j - A r r := by
  have zeroE (u v : Fin n) : promise.E u v = 0 := by
    by_contra he
    have hm : v ∈ univ.filter (fun t => promise.E u t ≠ 0) := by simpa using he
    have hp := card_pos.mpr ⟨v,hm⟩
    have hz := promise.row_degree u
    omega
  have eqn (u v : Fin n) : (A u v : ℝ) = promise.b u + promise.c v := by
    simpa [zeroE] using promise.entry u v
  exact_mod_cast (show (A i j : ℝ) = (A i r : ℝ) + (A r j : ℝ) - (A r r : ℝ) by
    rw [eqn,eqn,eqn,eqn]; ring)

structure Output (n : ℕ) where
  recovered : Baseline.Matrix n
  row : Fin n
  col : Fin n
  value : ℚ

private noncomputable def readCross {n : ℕ} (r : Fin n) (B : Fin n × Fin n → ℚ) : Output n := by
  classical
  haveI : Nonempty (Fin n) := ⟨r⟩
  let i := (exists_max_image univ (fun i => B (i,r)) univ_nonempty).choose
  let j := (exists_min_image univ (fun j => B (r,j)) univ_nonempty).choose
  let R := fun u v => B (u,r) + B (r,v) - B (r,r)
  exact ⟨R,i,j,R i j⟩

private theorem readCross_correct {n : ℕ} (r : Fin n) (A : Baseline.Matrix n)
    (promise : Baseline.RealSparse A 0) (B : Fin n × Fin n → ℚ)
    (hcol : ∀ i, A i r = B (i,r)) (hrow : ∀ j, A r j = B (r,j)) :
    let out := readCross r B
    out.recovered = A ∧ out.value = A out.row out.col ∧
      (∀ i, A i out.col ≤ out.value) ∧ (∀ j, out.value ≤ A out.row j) ∧
      (out.value : ℝ) = gameValue (fun i j => (A i j : ℝ)) := by
  classical
  let _ : Nonempty (Fin n) := ⟨r⟩
  let out := readCross r B
  have hrec (i j : Fin n) : A i j = B (i,r) + B (r,j) - B (r,r) := by
    rw [cross_identity A promise r i j, hcol, hrow, hcol]
  have val : out.value = A out.row out.col := (hrec _ _).symm
  have hr (i : Fin n) : B (i,r) ≤ B (out.row,r) :=
    (exists_max_image univ (fun k => B (k,r)) univ_nonempty).choose_spec.2 i (mem_univ i)
  have hc (j : Fin n) : B (r,out.col) ≤ B (r,j) :=
    (exists_min_image univ (fun k => B (r,k)) univ_nonempty).choose_spec.2 j (mem_univ j)
  have row (i : Fin n) : A i out.col ≤ out.value := by
    rw [val,hrec i out.col,hrec out.row out.col]; linarith [hr i]
  have col (j : Fin n) : out.value ≤ A out.row j := by
    rw [val,hrec out.row out.col,hrec out.row j]; linarith [hc j]
  refine ⟨funext (fun i => funext (fun j => (hrec i j).symm)),val,row,col,?_⟩
  let pure (a : Fin n) : Mix (Fin n) := ⟨Pi.single a 1,single_mem_stdSimplex ℝ a⟩
  have mean_pure (a : Fin n) (f : Fin n → ℝ) : mean (pure a) f = f a := by
    simp [mean,pure,Pi.single_apply,ite_mul]
  have hl : lower (fun i j => (A i j : ℝ)) (pure out.row) (out.value : ℝ) := by
    intro j
    rw [mean_pure]
    exact Rat.cast_le.mpr (col j)
  have hu : upper (fun i j => (A i j : ℝ)) (pure out.col) (out.value : ℝ) := by
    intro i
    rw [mean_pure]
    exact Rat.cast_le.mpr (row i)
  exact le_antisymm (bounds_value hl hu).1 (bounds_value hl hu).2

/-- A history-only rule making exactly 2n-1 queries in one batch recovers
all entries, both pure optimal actions, and the exact maximin value. -/
theorem one_batch {n : ℕ} (r : Fin n) :
    ∃ (ask : Rule (Fin n × Fin n) ℚ) (read : Transcript (Fin n × Fin n) ℚ → Output n),
      ∀ A : Baseline.Matrix n,
        let record := Paper01.Adaptive.run ask (fun _ p => A p.1 p.2) 1
        let out := read record
        queryCount record = 2*n-1 ∧ (Baseline.RealSparse A 0 →
          out.recovered = A ∧ out.value = A out.row out.col ∧
          (∀ i, A i out.col ≤ out.value) ∧ (∀ j, out.value ≤ A out.row j) ∧
          (out.value : ℝ) = gameValue (fun i j => (A i j : ℝ))) := by
  classical
  let C := (univ : Finset (Fin n)) ×ˢ {r}
  let R := ({r} : Finset (Fin n)) ×ˢ (univ.erase r)
  let Q := C ∪ R
  have disj : Disjoint C R := by
    refine disjoint_left.mpr ?_
    rintro ⟨i,j⟩ hi hj
    simp only [C, mem_product, mem_univ, mem_singleton, true_and] at hi
    exact (mem_erase.mp (mem_product.mp hj).2).1 hi
  have nr : 0 < n := lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  have size : Q.card = 2*n-1 := by
    rw [show Q = C ∪ R from rfl,card_union_of_disjoint disj]
    simp [C,R,card_erase_of_mem]
    omega
  let ask : Rule (Fin n × Fin n) ℚ := fun _ _ => Q.toList
  let read := fun h : Transcript (Fin n × Fin n) ℚ => readCross r (DegreeTwoExecutor.decode (h.headD []))
  refine ⟨ask,read,?_⟩
  intro A
  dsimp only
  constructor
  · simpa [ask, Paper01.Adaptive.run, queryCount] using size
  · intro promise
    apply readCross_correct r A promise
    · intro i
      exact DegreeTwoExecutor.decode_observed (fun p => A p.1 p.2) Q (i,r) (by simp [Q,C])
    · intro j
      apply DegreeTwoExecutor.decode_observed (fun p => A p.1 p.2) Q (r,j)
      by_cases h : j = r <;> simp [Q,C,R,h]

#print axioms one_batch
end Paper01.Upper.DegreeZero
