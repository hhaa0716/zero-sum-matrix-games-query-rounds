import GameAlternative
import SparseFeasible
import VirtualRow

/-! The empty branch of the sparse threshold test. The dual obtained from
minimax is indexed by the retained rows plus one virtual row. Sampling its
virtual component uniformly from the top real rows gives a genuine strategy. -/

namespace Paper01.Upper.SparseDual

open Finset
open Paper01.SparseMass

variable {m n : ℕ}

/-- Each component of an abstract row strategy can be replaced by an actual
row strategy with at most ε payoff loss. This works even if different
substitutes use some of the same physical rows. -/
theorem mix_substitutes {K : Type*} [Fintype K]
    (B : K → Fin n → ℝ) (A : Fin m → Fin n → ℝ)
    (x : K → ℝ) (hx : x ∈ stdSimplex ℝ K)
    (σ : K → Fin m → ℝ) (hσ : ∀ a, σ a ∈ stdSimplex ℝ (Fin m))
    (v ε : ℝ) (hsec : ∀ j, v ≤ ∑ a, x a * B a j)
    (hsub : ∀ a j, B a j - ε ≤ ∑ i, σ a i * A i j) :
    (fun i => ∑ a, x a * σ a i) ∈ stdSimplex ℝ (Fin m) ∧
    ∀ j, v - ε ≤ ∑ i, (∑ a, x a * σ a i) * A i j := by
  let z (i : Fin m) := ∑ a, x a * σ a i
  have total : ∑ i, z i = 1 := by
    simp only [z]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, fun a => (hσ a).2, mul_one] using hx.2
  refine ⟨⟨fun i => sum_nonneg (fun a _ => mul_nonneg (hx.1 a) ((hσ a).1 i)), total⟩, ?_⟩
  intro j
  calc
    v - ε ≤ (∑ a, x a * B a j) - ε := sub_le_sub_right (hsec j) _
    _ = ∑ a, x a * (B a j - ε) := by
      simp [mul_sub, sum_sub_distrib, ← sum_mul, hx.2]
    _ ≤ ∑ a, x a * ∑ i, σ a i * A i j :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hsub a j) (hx.1 a))
    _ = ∑ i, z i * A i j := by
      simp only [z, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]

private def augmented (A : Fin m → Fin n → ℝ) (V : Fin n → ℝ)
    (R : Finset (Fin m)) : Option ↥R → Fin n → ℝ
  | none, j => V j
  | some i, j => A i j

/-- The selection uses only the constrained matrix, and its threshold. -/
private noncomputable def corePick {K : Type*} [Fintype K] [Nonempty K] [Nonempty (Fin n)]
    (B : K → Fin n → ℝ) (v : ℝ) : K → ℝ := by
  classical
  exact if h : ¬ ∃ y ∈ stdSimplex ℝ (Fin n), ∀ i, ∑ j, B i j * y j ≤ v then
    Classical.choose (GameAlternative.row_of_infeasible B v h) else 0

private noncomputable def substitutes (R S : Finset (Fin m)) : Option ↥R → Fin m → ℝ
  | none => VirtualRow.uniform S
  | some i => Pi.single i.val 1

noncomputable def rowPick [Nonempty (Fin n)] (A : Fin m → Fin n → ℝ) (V : Fin n → ℝ)
    (R : Finset (Fin m)) (v : ℝ) (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  ∑ a, corePick (augmented A V R) v a * substitutes R S a i

theorem rowPick_local [Nonempty (Fin n)] (A A' : Fin m → Fin n → ℝ) (V : Fin n → ℝ)
    (R : Finset (Fin m)) (v : ℝ) (S : Finset (Fin m))
    (agree : ∀ i ∈ R, ∀ j, A i j = A' i j) :
    rowPick A V R v S = rowPick A' V R v S := by
  have h : augmented A V R = augmented A' V R := by
    funext i j
    cases i with
    | none => rfl
    | some i => exact agree i i.property j
  funext i
  unfold rowPick
  rw [h]

theorem rowPick_spec (A : Fin m → Fin n → ℝ) (V : Fin n → ℝ)
    (R : Finset (Fin m)) (v ε : ℝ) (S : Finset (Fin m))
    (hS : S.Nonempty) (hε : 0 ≤ ε) [Nonempty (Fin n)]
    (hempty : ¬ (feasible (fun h j => match h with | none => V j | some i => A i j) v
      (fun h => match h with | none => True | some i => i ∈ R)).Nonempty)
    (substitution : ∀ j, V j - ε ≤ ∑ i, VirtualRow.uniform S i * A i j) :
    rowPick A V R v S ∈ stdSimplex ℝ (Fin m) ∧
    ∀ j, v - ε ≤ ∑ i, rowPick A V R v S i * A i j := by
  classical
  let B := augmented A V R
  have notFeasible : ¬ ∃ y ∈ stdSimplex ℝ (Fin n), ∀ i, ∑ j, B i j * y j ≤ v := by
    rintro ⟨y, hy, hb⟩
    apply hempty
    refine ⟨y, hy, ?_⟩
    intro i hi
    cases i with
    | none => exact hb none
    | some i => exact hb (some ⟨i, hi⟩)
  let x := corePick B v
  have spe : x ∈ stdSimplex ℝ (Option ↥R) ∧ ∀ j, v < ∑ i, x i * B i j := by
    dsimp only [x, corePick]
    rw [dif_pos notFeasible]
    exact Classical.choose_spec (GameAlternative.row_of_infeasible B v notFeasible)
  obtain ⟨hx,sec⟩ := spe
  let σ := substitutes R S
  have distribution (a : Option ↥R) : σ a ∈ stdSimplex ℝ (Fin m) := by
    cases a with
    | none => exact ⟨VirtualRow.uniform_nonneg S, VirtualRow.uniform_sum S hS⟩
    | some i => exact single_mem_stdSimplex ℝ i.val
  apply mix_substitutes B A x hx σ distribution v ε (fun j => (sec j).le)
  intro a j
  cases a with
  | none => exact substitution j
  | some i => simpa [B, augmented, σ, substitutes, Pi.single_apply] using (sub_le_self (A i j) hε)

theorem empty_row (A : Fin m → Fin n → ℝ) (V : Fin n → ℝ)
    (R : Finset (Fin m)) (v ε : ℝ) (S : Finset (Fin m))
    (hS : S.Nonempty) (hε : 0 ≤ ε) [Nonempty (Fin n)]
    (hempty : ¬ (feasible (fun h j => match h with | none => V j | some i => A i j) v
      (fun h => match h with | none => True | some i => i ∈ R)).Nonempty)
    (substitution : ∀ j, V j - ε ≤ ∑ i, VirtualRow.uniform S i * A i j) :
    ∃ x ∈ stdSimplex ℝ (Fin m), ∀ j, v - ε ≤ ∑ i, x i * A i j :=
  ⟨_, rowPick_spec A V R v ε S hS hε hempty substitution⟩

#print axioms rowPick_local
#print axioms rowPick_spec
#print axioms empty_row

end Paper01.Upper.SparseDual


