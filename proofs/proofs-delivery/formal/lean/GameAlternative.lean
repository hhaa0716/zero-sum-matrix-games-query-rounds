import Mathlib.Topology.Sion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Tactic.Ring

/-! Finite zero-sum alternatives for the empty- and nonempty-feasibility
branches. Mixed strategies have arbitrary real weights. -/

namespace Paper01.GameAlternative

open Finset Set

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A finite weighted linear functional. -/
noncomputable def dot {K : Type*} [Fintype K] (c : K → ℝ) : (K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, c i • (LinearMap.proj i : (K → ℝ) →ₗ[ℝ] ℝ)

theorem dot_apply {K : Type*} [Fintype K] (c x : K → ℝ) :
    dot c x = ∑ i, c i * x i := by
  simp [dot, LinearMap.sum_apply, LinearMap.smul_apply]

noncomputable def pay (A : I → J → ℝ) (y : J → ℝ) (x : I → ℝ) : ℝ :=
  dot (fun i => dot (A i) y) x

theorem pay_swap (A : I → J → ℝ) (y : J → ℝ) (x : I → ℝ) :
    pay A y x = dot (fun j => dot (fun i => A i j) x) y := by
  simp only [pay, dot_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/-- Pure-deviation inequalities of a finite matrix saddle, allowing a compact
convex set of eligible column strategies at an intermediate stage. -/
theorem restricted_saddle [Nonempty I] (A : I → J → ℝ) (Y : Set (J → ℝ))
    (hY : Y.Nonempty) (hcv : Convex ℝ Y) (hcp : IsCompact Y) :
    ∃ y ∈ Y, ∃ x ∈ stdSimplex ℝ I,
      (∀ i, (∑ j, A i j * y j) ≤ pay A y x) ∧
      (∀ z ∈ Y, pay A y x ≤ pay A z x) := by
  classical
  let X := stdSimplex ℝ I
  have hX : X.Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩
  have hc (x : I → ℝ) : Continuous (fun y => pay A y x) := by
    simp only [pay_swap]
    apply LinearMap.continuous_on_pi
  have hv (x : I → ℝ) : QuasiconvexOn ℝ Y (fun y => pay A y x) := by
    simp only [pay_swap]
    exact ((dot _).convexOn hcv).quasiconvexOn
  have hc' (y : J → ℝ) : Continuous (pay A y) := (dot _).continuous_on_pi
  have hv' (y : J → ℝ) : QuasiconcaveOn ℝ X (pay A y) :=
    ((dot _).concaveOn (convex_stdSimplex ℝ I)).quasiconcaveOn
  obtain ⟨y, hy, x, hx, h⟩ := Sion.exists_isSaddlePointOn hY hcv hcp
    (fun x _ => (hc x).continuousOn.lowerSemicontinuousOn) (fun x _ => hv x)
    (convex_stdSimplex ℝ I) hX (isCompact_stdSimplex ℝ I)
    (fun y _ => (hc' y).continuousOn.upperSemicontinuousOn) (fun y _ => hv' y)
  refine ⟨y, hy, x, hx, ?_, fun z hz => h z hz x hx⟩
  intro i
  have key := h y hy (Pi.single i 1) (single_mem_stdSimplex ℝ i)
  simpa [pay, dot_apply, Pi.single_apply] using key

/-- No column distribution can keep every constrained row below v. A single
row distribution then guarantees strictly more than v against each column. -/
theorem row_of_infeasible [Nonempty I] [Nonempty J] (A : I → J → ℝ) (v : ℝ)
    (h : ¬ ∃ y ∈ stdSimplex ℝ J, ∀ i, ∑ j, A i j * y j ≤ v) :
    ∃ x ∈ stdSimplex ℝ I, ∀ j, v < ∑ i, x i * A i j := by
  classical
  have ne : (stdSimplex ℝ J).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary J)⟩
  obtain ⟨y, hy, x, hx, hu, hl⟩ := restricted_saddle A (stdSimplex ℝ J) ne
    (convex_stdSimplex ℝ J) (isCompact_stdSimplex ℝ J)
  have high : v < pay A y x := lt_of_not_ge (fun he => h ⟨y,hy,fun i => (hu i).trans he⟩)
  refine ⟨x, hx, fun j => ?_⟩
  have claim := high.trans_le (hl _ (single_mem_stdSimplex ℝ j))
  rw [pay_swap] at claim
  simpa [dot_apply, Pi.single_apply, mul_comm] using claim

#print axioms restricted_saddle
#print axioms row_of_infeasible

end Paper01.GameAlternative


