import SparseProtocol
import SparseScheduleCost
import SparseCostScale

/-! Entry cost of the history-causal §6–7 threshold trial on the original
rational board. The bound concerns the same plan used in stageCausal. -/

namespace Paper01.Upper.SparseProtocol
open Finset SparseRun SparseCostScale
open scoped Classical
variable {n : ℕ}

theorem full_branch_count (A : Board n) (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ)
    (small : ¬ Fits n d ε) :
    ∑ t ∈ range (stageLength ε), ((plan b c v ε d A) t).length = n^2 := by
  rw [Finset.sum_eq_single 0]
  · simp [plan, small, SparseRun.rowCells, sq]
  · intro r _ hr
    simp [plan, small, hr]
  · intro h
    simp [stageLength] at h

/-- The per-stage contribution excluding the separately accounted
baseline-recovery batch. It bounds even uncached, repeated queries. -/
theorem plan_raw_bound (A : Board n) (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ)
    (hd : 1 ≤ d) (he : 0 < ε)
    (degree : ∀ j, (univ.filter (fun i => residual A b c i j ≠ 0)).card ≤ d) :
    (↑(∑ t ∈ range (stageLength ε), ((plan b c v ε d A) t).length) : ℝ) ≤
      if n < 4*d+1 ∨ n < topCount d ε then (n:ℝ)^2 else stageQueries n d ε := by
  by_cases fit : Fits n d ε
  · have hf := fit.1
    have hM := fit.2
    have notSmall : ¬ (n < 4*d+1 ∨ n < topCount d ε) :=
      not_or_intro (not_lt.mpr hf) (not_lt.mpr hM)
    rw [if_neg notSmall]
    let p := instanceProblem A b c v ε d
    let M := topCount d ε
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hMp : 0 < M := Nat.ceil_pos.mpr (by positivity)
    have setup : (p.run 0).rows.card ≤ M := (topChoice_ok b M hMp hM).2.2.2.le
    have ht : 0 < p.τ := by change 0 < ε/(4*d); positivity
    have raw := SparseScheduleCost.operational_raw p d M (steps ε) ht degree setup
    simp only [plan, if_pos fit, stageLength]
    apply raw.trans
    change (n:ℝ) * (M:ℝ) + (steps ε:ℝ)*((n:ℝ)*(1+d)/(ε/(4*d))) ≤
      n*((M:ℝ)+(steps ε:ℝ)*(1+d)/(ε/(4*d)))
    apply le_of_eq
    ring
  · have small : n < 4*d+1 ∨ n < topCount d ε := by
      by_contra! h
      exact fit ⟨h.1,h.2⟩
    rw [if_pos small, full_branch_count A b c v ε d fit]
    norm_cast

theorem plan_stage_scale (A : Board n) (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ)
    (hd : 1 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1)
    (degree : ∀ j, (univ.filter (fun i => residual A b c i j ≠ 0)).card ≤ d) :
    (n:ℝ)*(6*d+2) + (↑(∑ t ∈ range (stageLength ε), ((plan b c v ε d A) t).length) : ℝ)
      ≤ 35*n*(d:ℝ)^2*ε⁻¹^(3/2:ℝ) := by
  exact (add_le_add le_rfl (plan_raw_bound A b c v ε d hd he degree)).trans
    (costEnvelope_le hd he he1)

#print axioms plan_raw_bound
#print axioms plan_stage_scale
end Paper01.Upper.SparseProtocol
