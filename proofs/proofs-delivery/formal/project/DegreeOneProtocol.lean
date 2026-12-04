import DegreeOneAlgorithm
import RealPromise

/-! The two-batch degree-one protocol on the original rational entry oracle.
Each matrix of observations represents an arbitrary extension of one batch
of replies. A single output works for all promised boards with those replies. -/

namespace Paper01.Upper.DegreeOne

open Finset Paper01.GameAlternative
open scoped Classical

private theorem exhaustive {n : ℕ} [Nonempty (Fin n)] (A : Fin n → Fin n → ℝ)
    (s : ℝ) (hs : 0 ≤ s) (M : ℕ) :
    ∃ (x y : Fin n → ℝ) (w : ℝ), Guarantee A x y w s M := by
  classical
  have ne : (stdSimplex ℝ (Fin n)).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary (Fin n))⟩
  obtain ⟨y,hy,x,hx,upper,lower⟩ := restricted_saddle A (stdSimplex ℝ (Fin n)) ne
    (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _)
  let w := pay A y x
  have lo (j : Fin n) : w ≤ ∑ i, x i * A i j := by
    calc
      w ≤ pay A (Pi.single j 1) x := lower _ (single_mem_stdSimplex ℝ j)
      _ = ∑ i, A i j * x i := by
        rw [pay_swap]
        simp [dot_apply, Pi.single_apply]
      _ = _ := Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  have hi (i : Fin n) : (∑ j, y j * A i j) ≤ w := by
    exact (Finset.sum_congr rfl (fun j _ => mul_comm (y j) (A i j))).le.trans (upper i)
  have hδ : 0 ≤ 2/(M:ℝ) := by positivity
  exact ⟨x,y,w,hx.1,hx.2,hy.1,hy.2,fun j => by linarith [lo j],
    fun i => by linarith [hi i], fun i j => by linarith [lo j, hi i]⟩

/-- Two batches suffice for degree one. The budget adds the cardinalities
of both batches, charging even repeated entries. The cutoff for the full
table and both query choices are independent of the hidden promise witness. -/
theorem two_batches {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : 0 < s) :
    ∃ Q₁ : Finset (Fin n × Fin n), ∀ B₁ : Baseline.Matrix n,
      ∃ Q₂ : Finset (Fin n × Fin n), Q₁.card + Q₂.card ≤ (8+2*⌈4/s⌉₊)*n ∧
      ∀ B₂ : Baseline.Matrix n, ∃ (x y : Fin n → ℝ) (w : ℝ),
      ∀ A : Baseline.Matrix n, Nonempty (Baseline.RealSparse A 1) →
        (∀ i j, (i,j) ∈ Q₁ → A i j = B₁ i j) →
        (∀ i j, (i,j) ∈ Q₂ → A i j = B₂ i j) →
        Guarantee (fun i j => (A i j : ℝ)) x y w s ⌈4/s⌉₊ := by
  classical
  let ref : Fin n := ⟨0,hn⟩
  let : Nonempty (Fin n) := ⟨ref⟩
  let M := ⌈4/s⌉₊
  have hM : 0 < M := Nat.ceil_pos.mpr (by positivity)
  by_cases fits : 5 ≤ n ∧ M ≤ n
  · obtain ⟨rows,cols,hr,hc,hcost,hrec⟩ := Baseline.fixed_batch (d := 1) fits.1
    let Q₁ := (univ ×ˢ cols) ∪ (rows ×ˢ univ)
    refine ⟨Q₁, ?_⟩
    intro B₁
    let b := Baseline.rowBase B₁ cols ref
    let c := Baseline.colBase B₁ rows cols ref
    obtain ⟨Q₂,hQ₂,solve⟩ := second_round (fun i => (b i:ℝ)) (fun j => (c j:ℝ)) s M
      hs hM fits.2 (Nat.le_ceil _)
    refine ⟨Q₂,?_,?_⟩
    · calc
        Q₁.card + Q₂.card ≤ n*8 + 2*M*n := Nat.add_le_add hcost hQ₂
        _ = (8+2*⌈4/s⌉₊)*n := by dsimp [M]; ring
    intro B₂
    obtain ⟨x,y,w,hxy⟩ := solve (fun i j => (B₂ i j:ℝ))
    refine ⟨x,y,w,?_⟩
    rintro A ⟨promise⟩ agree₁ agree₂
    obtain ⟨r,_,_,hE⟩ := promise.normalized (by omega) ref
    obtain ⟨hrow,hcol⟩ := Baseline.local_reads (A := A) (A' := B₁) rows cols ref
      (by
        intro i j h
        apply agree₁
        simpa only [Q₁, mem_union, mem_product, mem_univ, true_and, and_true,
          or_comm] using h)
    apply hxy (fun i j => (A i j:ℝ)) promise.E
    · intro i j h
      exact_mod_cast agree₂ i j h
    · intro i j
      have eq := (hrec A r ref).2 i j
      rw [hrow i, hcol j] at eq
      have e : A i j = b i + c j + r.E i j := by dsimp [b,c]; linarith
      simpa only [Rat.cast_add,hE] using congrArg (fun z : ℚ => (z:ℝ)) e
    · intro i j
      rw [← hE]
      exact_mod_cast abs_le.mp (Baseline.amplitude r (by omega) i j).2.2
    · exact promise.row_degree
    · exact promise.col_degree
  · refine ⟨univ, ?_⟩
    intro B₁
    refine ⟨∅, ?_, ?_⟩
    · simp only [card_univ, Fintype.card_prod, Fintype.card_fin, card_empty, add_zero]
      exact Nat.mul_le_mul_right n (by dsimp [M] at fits; omega)
    intro _
    obtain ⟨x,y,w,hw⟩ := exhaustive (fun i j => (B₁ i j:ℝ)) s hs.le M
    refine ⟨x,y,w,?_⟩
    intro A _ agree₁ _
    have e : A = B₁ := funext fun i => funext fun j => agree₁ i j (mem_univ _)
    subst A
    exact hw

#print axioms two_batches
end Paper01.Upper.DegreeOne
