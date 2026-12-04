import GapCutIndex

/-! Finite-index deterministic conversion used by the physical pool law. -/
namespace Paper01.GapCutIndexedFit
open Finset GapCutFit GapCutProgress GapCutFinite FrontCover Upper.DenseTransfer
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {H : ℕ}

theorem fit {A : I → J → ℝ} {bs bl : ℝ} (S : GapCut.Stage A bs bl)
    (b u δ : Fin (H+1) → ℝ) (B tol : ℝ) (mu : Monotone u)
    (beq : b = fun j => B/u j) (total : (∑ i, δ i) ≤ tol)
    (R : Fin (H+1) → Set I) (C : Fin (H+1) → Set J) (hR : Monotone R) (hC : Monotone C)
    (rowPoly : S.rows = GapCutLocal.poly R b) (colPoly : S.cols = GapCutLocal.poly C b)
    (p nx : I → ℝ) (q ny : J → ℝ) (hp : Simplex p) (hx : Simplex nx)
    (hq : Simplex q) (hy : Simplex ny)
    (hit : ∀ i, ColumnCover (fun (_ : Unit) r => dot S.y (A r)) (R i)
      (fun j => Real.exp (u i)*p j) (δ i) ∧
      ColumnCover (fun (_ : Unit) j => dot S.x (fun r => A r j)) (C i)
      (fun j => Real.exp (u i)*q j) (δ i))
    (rt : ∀ i, (∑ j, max (nx j-Real.exp (u i)*p j) 0) ≤ b i)
    (ct : ∀ i, (∑ j, max (ny j-Real.exp (u i)*q j) 0) ≤ b i) :
    GapCut.Represents S nx ny tol := by
  have fitted : GapCut.Represents S nx ny (∑ i ∈ range (H+1), extend δ i) := by
    refine represents (H:=H) S (extend u) B (extend_mono u mu) p nx q ny hp hx hq hy
      (cumulative R) (cumulative C) (cumulative_mono R hR) (cumulative_mono C hC)
      ?_ ?_ (extend δ) ?_ ?_ ?_ ?_
    · rw [levels_cumulative,levels_limits,←beq]; exact rowPoly
    · rw [levels_cumulative,levels_limits,←beq]; exact colPoly
    · intro i hi
      simpa only [cumulative, Nat.add_sub_cancel, caps, extend, min_eq_left (by omega : i ≤ H)] using
        (hit ⟨i,hi⟩).1
    · intro i hi
      simpa only [cumulative, Nat.add_sub_cancel, caps, extend, min_eq_left (by omega : i ≤ H)] using
        (hit ⟨i,hi⟩).2
    · intro i
      simpa only [caps, extend_at, beq, tailMass] using rt i
    · intro i
      simpa only [caps, extend_at, beq, tailMass] using ct i
  rw [sum_extend] at fitted
  obtain ⟨⟨x,hx',xe⟩,⟨y,hy',ye⟩⟩ := fitted
  exact ⟨⟨x,hx',xe.trans total⟩,⟨y,hy',ye.trans total⟩⟩

#print axioms fit
end
end Paper01.GapCutIndexedFit
