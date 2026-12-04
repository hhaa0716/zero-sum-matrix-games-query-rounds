import ZeroError
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! The bounded integer LP for a binary game with w row actions. Coordinate
zero is value, and successor coordinates form the row distribution. -/
namespace Paper01.GapGameLP
open Finset Paper01.Upper.IntervalSolver
open scoped BigOperators Matrix
noncomputable section

variable {w : ℕ} {J : Type*}
abbrev Constraints (w : ℕ) (J : Type*) := (Bool ⊕ Bool) ⊕ (Fin w ⊕ J)

def coeff (A : Fin w → J → ℤ) : Constraints w J → Fin (w+1) → ℤ
  | .inl (.inl false) => Fin.cons (-1) (fun _ => 0)
  | .inl (.inl true) => Fin.cons 1 (fun _ => 0)
  | .inl (.inr false) => Fin.cons 0 (fun _ => 1)
  | .inl (.inr true) => Fin.cons 0 (fun _ => -1)
  | .inr (.inl i) => Fin.cons 0 (fun j => if i=j then -1 else 0)
  | .inr (.inr j) => Fin.cons 1 (fun i => -A i j)

def rhs : Constraints w J → ℤ
  | .inl (.inl false) => 0
  | .inl (.inl true) => 1
  | .inl (.inr false) => 1
  | .inl (.inr true) => -1
  | .inr _ => 0

def region (A : Fin w → J → ℤ) : Set (Fin (w+1) → ℝ) :=
  {z | ∀ i : Constraints w J,
    (∑ k, (coeff A i k : ℝ) * z k) ≤ (rhs i : ℝ)}

theorem coeff_abs_le (A : Fin w → J → ℤ) (bin : ∀ i j, A i j=0 ∨ A i j=1)
    (i : Constraints w J) (k : Fin (w+1)) : |coeff A i k| ≤ 1 := by
  rcases i with (a|b) | (r|j)
  · cases a <;> refine Fin.cases ?_ (fun k => ?_) k <;> norm_num [coeff]
  · cases b <;> refine Fin.cases ?_ (fun k => ?_) k <;> norm_num [coeff]
  · refine Fin.cases ?_ (fun k => ?_) k
    · norm_num [coeff]
    · by_cases h : r=k <;> norm_num [coeff,h]
  · refine Fin.cases ?_ (fun k => ?_) k
    · norm_num [coeff]
    · rcases bin k j with h|h <;> norm_num [coeff,h]

theorem rhs_abs_le (i : Constraints w J) : |rhs i| ≤ 1 := by
  rcases i with (a|b) | (r|j)
  · cases a <;> norm_num [rhs]
  · cases b <;> norm_num [rhs]
  · norm_num [rhs]
  · norm_num [rhs]

theorem mem_region (A : Fin w → J → ℤ) (z : Fin (w+1) → ℝ) :
    z ∈ region A ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ (∀ i : Fin w, 0 ≤ z i.succ) ∧
      (∑ i : Fin w, z i.succ) = 1 ∧
      ∀ j : J, z 0 ≤ ∑ i : Fin w, (A i j : ℝ) * z i.succ := by
  constructor
  · intro h
    have h0 := h (.inl (.inl false))
    have h1 := h (.inl (.inl true))
    have hs := h (.inl (.inr false))
    have ht := h (.inl (.inr true))
    simp [coeff,rhs,Fin.sum_univ_succ] at h0 h1 hs ht
    refine ⟨h0,h1,?_,le_antisymm hs ht,?_⟩
    · intro i
      have hi := h (.inr (.inl i))
      simpa [coeff,rhs,Fin.sum_univ_succ,ite_mul] using hi
    · intro j
      have hj := h (.inr (.inr j))
      simp [coeff,rhs,Fin.sum_univ_succ] at hj
      linarith
  · rintro ⟨h0,h1,hn,hs,hj⟩ i
    rcases i with (a|b) | (r|j)
    · cases a <;> simp [coeff,rhs,Fin.sum_univ_succ,h0,h1]
    · cases b <;> simp [coeff,rhs,Fin.sum_univ_succ,hs]
    · simpa [coeff,rhs,Fin.sum_univ_succ,ite_mul] using hn r
    · simp [coeff,rhs,Fin.sum_univ_succ]
      linarith [hj j]

theorem compact (A : Fin w → J → ℤ) : IsCompact (region A) := by
  have cl : IsClosed (region A) := by
    change IsClosed {z : Fin (w+1) → ℝ | ∀ i : Constraints w J,
      (∑ k, (coeff A i k : ℝ) * z k) ≤ (rhs i : ℝ)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : Fin (w+1) → ℝ) 1) isCompact_Icc cl
  intro z hz
  obtain ⟨h0,h1,hn,hs,_⟩ := (mem_region A z).mp hz
  constructor
  · intro k
    exact Fin.cases h0 hn k
  · intro k
    refine Fin.cases h1 (fun j => ?_) k
    have h := Finset.single_le_sum (f := fun i : Fin w => z i.succ)
       (fun i _ => hn i) (Finset.mem_univ j)
    simpa [hs] using h

/-- Projecting out all strategy coordinates yields an optimum at the
game value specified by the manuscript's scalar entry-query model. -/
theorem optimum [Fintype J] [Nonempty J] [NeZero w] (A : Fin w → J → ℤ)
    (bin : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∃ z ∈ region A, z 0 = gameValue (fun i j => (A i j : ℝ)) ∧
      ∀ z' ∈ region A, z' 0 ≤ z 0 := by
  classical
  let mat (i : Fin w) (j : J) : ℝ := A i j
  obtain ⟨x,y,pair⟩ := Paper01.Upper.ZeroError.exact_pair mat
  let l := Paper01.Upper.ZeroError.lo mat x
  let u := Paper01.Upper.ZeroError.hi mat y
  have cert := Paper01.Upper.ZeroError.certificate_sound mat x y
  change lower mat x l ∧ upper mat y u at cert
  change u - l ≤ 0 at pair
  have brackets := bounds_value cert.1 cert.2
  have exactl : l = gameValue mat := by linarith [brackets.1,brackets.2]
  have unit (i j) : mat i j ∈ Set.Icc (0:ℝ) 1 := by
    rcases bin i j with h|h <;> norm_num [mat,h]
  have ub := sound_initial unit x y
  change lower mat x 0 ∧ upper mat y 1 at ub
  have vlo : 0 ≤ l := (bounds_value ub.1 ub.2).1.trans exactl.ge
  have vhi : l ≤ 1 := exactl.le.trans (bounds_value ub.1 ub.2).2
  let z : Fin (w+1) → ℝ := Fin.cons l x.val
  refine ⟨z, (mem_region A z).2 ?_, exactl, ?_⟩
  · refine ⟨vlo,vhi,fun i => x.property.1 i,?_,?_⟩
    · simpa only [z,Fin.cons_succ] using x.property.2
    · intro j
      simpa [z,mat,mean,mul_comm] using cert.1 j
  · intro z' hz'
    obtain ⟨_,_,hn,hs,hl⟩ := (mem_region A z').1 hz'
    let x' : Mix (Fin w) := ⟨fun i => z' i.succ,hn,hs⟩
    have hl' : lower mat x' (z' 0) := by
      intro j
      simpa [mat,x',mean,mul_comm] using hl j
    have := weak_duality hl' cert.2
    change z' 0 ≤ l
    linarith

#print axioms coeff_abs_le
#print axioms mem_region
#print axioms compact
#print axioms optimum

end
end Paper01.GapGameLP
