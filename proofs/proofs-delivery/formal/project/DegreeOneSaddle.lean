import DegreeOne
import GameAlternative

/-! Exact finite minimax on the retained actions plus one virtual action
per side. The core always contains at least its two virtual actions. -/

namespace Paper01.Upper.DegreeOne

open Finset Paper01.GameAlternative
open scoped BigOperators Classical
noncomputable section

private def extend {I : Type*} (P : I → Prop) (f : Subtype P → ℝ) (i : I) : ℝ :=
  if hi : P i then f ⟨i, hi⟩ else 0

private theorem extend_sum {I : Type*} [Fintype I] (P : I → Prop)
    (f : Subtype P → ℝ) (g : I → ℝ) :
    (∑ i, extend P f i * g i) = ∑ i : Subtype P, f i * g i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i => extend P f i * g i)]
  have realTerm (i : Subtype P) : extend P f i = f i := by simp [extend, i.property]
  have zeroTerm (i : Subtype (fun z => ¬ P z)) : extend P f i = 0 := by
    simp [extend, i.property]
  simp only [realTerm,zeroTerm,zero_mul,Finset.sum_const_zero,add_zero]

private def ofCore {I : Type*} [Fintype I] (P : I → Prop)
    (p : Option (Subtype P) → ℝ) (hp : p ∈ stdSimplex ℝ _) : Weights (𝕜 := ℝ) P where
  real := extend P (p ∘ some)
  virtual := p none
  real_nonneg i := by unfold extend; split_ifs <;> first | apply hp.1 | exact le_rfl
  virtual_nonneg := hp.1 _
  outside i hi := by simp [extend, hi]
  total := by
    have hx := extend_sum P (p ∘ some) (fun _ => 1)
    simp only [mul_one] at hx
    rw [hx, add_comm]
    exact (Fintype.sum_option p).symm.trans hp.2

private theorem core_expectation {I : Type*} [Fintype I] (P : I → Prop)
    (p : Option (Subtype P) → ℝ) (hp : p ∈ stdSimplex ℝ _)
    (g : I → ℝ) (v : ℝ) :
    (∑ i, (ofCore P p hp).real i * g i) + (ofCore P p hp).virtual * v =
    p none * v + ∑ i : Subtype P, p (some i) * g i.val := by
  change (∑ i, extend P (p ∘ some) i * g i) + p none * v = _
  rw [extend_sum, add_comm]
  rfl

/-- The retained core has an exact real saddle certificate. Applied on the
observed core, this is a local computation and does not query the full input. -/
theorem exists_coreCertificate {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (b : I → ℝ) (c : J → ℝ) (E : I → J → ℝ)
    (t q : ℝ) : ∃ w, Nonempty (CoreCertificate b c E t q w) := by
  classical
  let P := KeepRow (fun i => t < b i) (fun j => c j < q) E
  let Q := KeepCol (fun i => t < b i) (fun j => c j < q) E
  let R := Option (Subtype P)
  let C := Option (Subtype Q)
  let A : R → C → ℝ
    | none, none => t+q
    | none, some j => t+c j.val
    | some i, none => b i.val+q
    | some i, some j => b i.val+c j.val+E i.val j.val
  have nC : (stdSimplex ℝ C).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (none : C)⟩
  obtain ⟨y,hy,x,hx,hrow,hcol⟩ := restricted_saddle A (stdSimplex ℝ C) nC
    (convex_stdSimplex ℝ C) (isCompact_stdSimplex ℝ C)
  let w := pay A y x
  have lo (j : C) : w ≤ ∑ i, x i * A i j := by
    calc
      w ≤ pay A (Pi.single j 1) x := hcol _ (single_mem_stdSimplex ℝ j)
      _ = ∑ i, A i j * x i := by
        rw [pay_swap]
        simp [dot_apply,Pi.single_apply]
        rw [Finset.sum_eq_single j (fun _ _ hij => if_neg hij) (by simp)]
        simp
      _ = _ := Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  have up (i : R) : (∑ j, y j * A i j) ≤ w := by
    exact (Finset.sum_congr rfl (fun j _ => mul_comm (y j) (A i j))).le.trans (hrow i)
  refine ⟨w, ⟨{
    x := ofCore P x hx
    y := ofCore Q y hy
    xInside := ?_
    xVirtual := ?_
    yInside := ?_
    yVirtual := ?_
  }⟩⟩
  · intro j hj
    rw [core_expectation]
    have H := lo (some ⟨j,hj⟩)
    simpa only [R,Fintype.sum_option,A] using H
  · rw [core_expectation]
    have H := lo none
    simpa only [R,Fintype.sum_option,A] using H
  · intro i hi
    rw [core_expectation]
    have H := up (some ⟨i,hi⟩)
    simpa only [C,Fintype.sum_option,A] using H
  · rw [core_expectation]
    have H := up none
    simpa only [C,Fintype.sum_option,A] using H

#print axioms exists_coreCertificate

end
end Paper01.Upper.DegreeOne
