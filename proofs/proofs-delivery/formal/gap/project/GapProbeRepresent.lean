import GapProbeFitLaw
import GapCutIndexedFit
import GapExecCenterCut

/-! The actual indexed pool event yields the two representations against
the actual saddle after any record-dependent choice of posterior centers. -/
namespace Paper01.GapProbeRepresent
open Finset BinaryReduction.FrontTwoBatch FrontHistLocal GapProbeMarginal
open Upper.IntervalSolver Upper.DenseTransfer GapCutFit GapCutProgress GapCutFinite
noncomputable section
variable {n d l H : ℕ} {ns : Fin (H+1) → ℕ}

theorem covered (tier : Fin l → Fin H) (b u δ : Fin (H+1) → ℝ) (B tol : ℝ)
    (mu : Monotone u) (beq : b = fun j => B/u j) (total : (∑ i, δ i) ≤ tol)
    (picks : ∀ i, Pick d l (ns i))
    (sub : ∀ (o : Side n d l) i, Set.range (get (picks i) o) ⊆
      GapExecSolver.cumulative tier o.1 o.2 i)
    (hd : 0 < d) (hb : ∀ j, 0 ≤ b j) (A : Board n)
    (hA : ∀ i j, mat A i j ∈ Set.Icc 0 1) (p q : Mix (Fin n)) (v : Probe n d l)
    (good : GapProbeFitLaw.Covered tier b (fun i => Real.exp (u i)) δ picks (mat A) p q v)
    (nx ny : Mix (Fin n))
    (rt : ∀ i, GapExecCenter.excess p nx (u i) ≤ b i)
    (ct : ∀ i, GapExecCenter.excess q ny (u i) ≤ b i) :
    GapCut.Represents (GapExecSolver.stage tier b hd hb v A hA) nx.val ny.val tol := by
  let S := GapExecSolver.stage tier b hd hb v A hA
  let R := GapExecSolver.cumulative tier v.smallRows v.largeRows
  let C := GapExecSolver.cumulative tier v.smallCols v.largeCols
  have hR : Monotone R := GapExecSolver.prefix_mono ..
  have hC : Monotone C := GapExecSolver.prefix_mono ..
  have hit := GapProbeFitLaw.stage_covers tier b (fun i => Real.exp (u i)) δ
    picks sub hd hb A hA p q v good
  have rowPoly : S.rows = GapCutLocal.poly R b := rfl
  have colPoly : S.cols = GapCutLocal.poly C b := rfl
  exact GapCutIndexedFit.fit S b u δ B tol mu beq total R C hR hC rowPoly colPoly
    p.val nx.val q.val ny.val p.property nx.property q.property ny.property hit rt ct

#print axioms covered
end
end Paper01.GapProbeRepresent
