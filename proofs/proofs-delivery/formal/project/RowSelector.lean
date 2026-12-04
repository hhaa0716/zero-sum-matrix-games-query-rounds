import RestrictedSolve

/-! An infeasible dense stage returns a row certificate that depends only
on entries of the rows that have already been read. -/
namespace Paper01.Upper.RowSelector

open Paper01.Upper.DenseTransfer Paper01.Upper.RestrictedSolve
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def extend (B : Set I) (x : B → ℝ) (i : I) : ℝ :=
  ∑ t : B, if t.val = i then x t else 0

theorem extend_total (B : Set I) (x : B → ℝ) :
    ∑ i, extend B x i = ∑ t, x t := by
  unfold extend
  rw [Finset.sum_comm]
  simp

theorem extend_dot (B : Set I) (x : B → ℝ) (f : I → ℝ) :
    dot (extend B x) f = dot x (fun t => f t.val) := by
  simp only [dot, extend, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem extend_outside (B : Set I) (x : B → ℝ) (i : I) (hi : i ∉ B) :
    extend B x i = 0 := by
  have h (t : B) : t.val ≠ i := fun e => hi (e ▸ t.property)
  simp [extend, h]

def Secures (M : I → J → ℝ) (v : ℝ) (x : I → ℝ) : Prop :=
  Simplex x ∧ ∀ j, v < dot x (fun i => M i j)

noncomputable def pickRestricted (M : I → J → ℝ) (v : ℝ) : Option (I → ℝ) :=
  if h : ∃ x, Secures M v x then some h.choose else none

noncomputable def rowPick (A : I → J → ℝ) (B : Set I) (v : ℝ) : Option (I → ℝ) :=
  (pickRestricted (fun (i : B) => A i.val) v).map (extend B)

omit [Fintype J] in
/-- Any two full matrices with identical observations produce exactly the
same returned row distribution, including its tie breaking. -/
theorem rowPick_agrees {A A' : I → J → ℝ} (B : Set I) (v : ℝ)
    (agree : ∀ i ∈ B, ∀ j, A i j = A' i j) : rowPick A B v = rowPick A' B v := by
  have h : (fun i : B => A i.val) = (fun i : B => A' i.val) :=
    funext fun i => funext (agree i.val i.property)
  unfold rowPick
  rw [h]

/-- The genuine empty-feasible-set branch, on any positive column dimension.
The certificate is selected on the restricted known submatrix, then extended
by zero to the row coordinates of the original game. -/
theorem early_row [Nonempty J] (A : I → J → ℝ) (B : Set I) (v : ℝ)
    (h : ¬ (feasible A B v).Nonempty) :
    ∃ x, rowPick A B v = some x ∧ Simplex x ∧ (∀ i, i ∉ B → x i = 0) ∧
      ∀ j, v < dot x (fun i => A i j) := by
  have ne : B.Nonempty := by
    by_contra he
    apply h
    refine ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary J),?_⟩
    intro i hi
    exact (he ⟨i,hi⟩).elim
  let _ : Nonempty B := ne.to_subtype
  let M := fun (i : B) (j : J) => A i.val j
  have noY : ¬ ∃ y ∈ stdSimplex ℝ J, ∀ i : B, ∑ j, M i j * y j ≤ v := by
    rintro ⟨y, hy, hrows⟩
    apply h
    refine ⟨y,hy,fun i hi => ?_⟩
    simpa only [dot,M,mul_comm] using hrows ⟨i,hi⟩
  obtain ⟨x, hx, hwin⟩ := Paper01.GameAlternative.row_of_infeasible M v noY
  have avail : ∃ x, Secures M v x := ⟨x,hx,hwin⟩
  let x₀ := avail.choose
  have good : Secures M v x₀ := avail.choose_spec
  refine ⟨extend B x₀, ?_, ⟨fun i => ?_,?_⟩, extend_outside B x₀, ?_⟩
  · change (pickRestricted M v).map (extend B) = some (extend B x₀)
    simp [pickRestricted,avail,x₀]
  · exact Finset.sum_nonneg (fun t _ => by split_ifs <;> first | exact good.1.1 t | rfl)
  · rw [extend_total]
    exact good.1.2
  · intro j
    rw [extend_dot]
    exact good.2 j

#print axioms rowPick_agrees
#print axioms early_row

end Paper01.Upper.RowSelector
