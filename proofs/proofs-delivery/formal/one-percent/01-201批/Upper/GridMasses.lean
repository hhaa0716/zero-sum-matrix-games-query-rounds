import CrossTrimmedRun

/-! Payoff-specific simultaneous mass inequalities of the ideal phases.
The masses come from the two global saddle strategies, so the sum of the
masses on each side is at most one over the whole execution. -/
namespace BinaryReduction.GridMasses

open Finset Paper01.Upper.IntervalSolver Paper01.Upper.ZeroError
open BinaryReduction.CrossHistory BinaryReduction.CrossRun
open scoped Classical
noncomputable section

private theorem mass_budget {I : Type*} [Fintype I] {T : ℕ}
    (x : Mix I) (E : Fin T → I → Prop)
    (unique : ∀ i t u, E t i → E u i → t = u) :
    let a := fun t => mean x (fun i => if E t i then (1:ℝ) else 0)
    (∀ t, a t ∈ Set.Icc 0 1) ∧ ∑ t, a t ≤ 1 := by
  classical
  dsimp only
  constructor
  · intro t
    constructor
    · simpa using mean_mono x (f:=fun _ => (0:ℝ))
        (g:=fun i => if E t i then 1 else 0) (fun i => by split <;> norm_num)
    · simpa using mean_mono x (g:=fun _ => (1:ℝ))
        (f:=fun i => if E t i then 1 else 0) (fun i => by split <;> norm_num)
  · have each (i : I) : (∑ t, if E t i then (1:ℝ) else 0) ≤ 1 := by
      by_cases h : ∃ t, E t i
      · obtain ⟨u,hu⟩ := h
        have eqv (t : Fin T) : E t i ↔ t = u :=
          ⟨fun ht => unique _ _ _ ht hu,fun e => e ▸ hu⟩
        simp [eqv]
      · simp [show ∀ t, ¬E t i from fun t ht => h ⟨t,ht⟩]
    change (∑ t, ∑ i, x.val i * (if E t i then 1 else 0)) ≤ 1
    rw [sum_comm]
    calc
      _ = ∑ i, x.val i * (∑ t, if E t i then (1:ℝ) else 0) := by simp_rw [mul_sum]
      _ ≤ ∑ i, x.val i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i) (x.property.1 i)
      _ = 1 := by simpa using x.property.2

private theorem mean_affine {I : Type*} [Fintype I] (x : Mix I)
    (f : I → ℝ) (c d : ℝ) :
    mean x (fun i => c+d*f i) = c+d*mean x f := by
  have e : (∑ i, x.val i*c) = c := mean_const x c
  unfold mean
  simp only [mul_add, sum_add_distrib, e, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem optimal {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℝ) :
    lower A (fallback A).1 (gameValue A) ∧ upper A (fallback A).2 (gameValue A) := by
  let x := (fallback A).1
  let y := (fallback A).2
  have h := certificate_sound A x y
  change lower A x (lo A x) ∧ upper A y (hi A y) at h
  have v := bounds_value h.1 h.2
  have g : hi A y - lo A x ≤ 0 := fallback_gap A
  exact ⟨fun j => (by linarith : gameValue A ≤ lo A x).trans (h.1 j),
    fun i => (h.2 i).trans (by linarith : hi A y ≤ gameValue A)⟩

/-- For every seed and every bounded board, its global value simultaneously
satisfies the two disjoint-budget inequalities at each ideal phase. -/
theorem ideal_mass_bounds {n m T : ℕ} [NeZero n] [NeZero m]
    (A : Board n) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) (r c : Fin m → Fin n) :
    let w := fun t : Fin T => (phaseAt A δ (seed r c) (select A hA hδ) t).w
    gameValue A ∈ Set.Icc 0 1 ∧ (∀ t, w t ∈ Set.Icc 0 1) ∧ ∃ a b : Fin T → ℝ,
      (∀ t, a t ∈ Set.Icc 0 1) ∧ (∀ t, b t ∈ Set.Icc 0 1) ∧
      (∑ t, a t) ≤ 1 ∧ (∑ t, b t) ≤ 1 ∧
      (∀ t, gameValue A ≤ w t + δ + (1-w t)*a t) ∧
      (∀ t, w t - δ - w t*b t ≤ gameValue A) := by
  classical
  let S := seed r c
  let F := select A hA hδ
  let R := ideal A δ S F
  let p := phaseAt A δ S F
  have val (t : ℕ) : valid A (R t) (pick A hA hδ (R t)) := by
    have hr : r 0 ∈ (R t).rows :=
      rows_mono A δ S F (Nat.zero_le t) (mem_image_of_mem r (mem_univ 0))
    have hc : c 0 ∈ (R t).cols :=
      cols_mono A δ S F (Nat.zero_le t) (mem_image_of_mem c (mem_univ 0))
    rw [pick, dif_pos (show (R t).rows.Nonempty ∧ (R t).cols.Nonempty from
      ⟨⟨_, hr⟩, ⟨_, hc⟩⟩)]
    exact Subtype.property _
  have safe (t : ℕ) : locallySafe A δ (R t) (p t) := by
    simpa [locallySafe, p, R, F, phaseAt, select, empirical_mean] using (val t).2
  obtain ⟨ru,cu⟩ := no_second_violation (T:=T) A δ S F (fun t _ => safe t)
  let x := (fallback A).1
  let y := (fallback A).2
  let P (t : Fin T) (i : Fin n) := (p t).w+δ < mean (p t).y (A i)
  let Q (t : Fin T) (j : Fin n) := mean (p t).x (fun i => A i j) < (p t).w-δ
  let a (t : Fin T) := mean x (fun i => if P t i then (1:ℝ) else 0)
  let b (t : Fin T) := mean y (fun j => if Q t j then (1:ℝ) else 0)
  obtain ⟨ha,sa⟩ := mass_budget x P ru
  obtain ⟨hb,sb⟩ := mass_budget y Q cu
  have init := sound_initial hA x y
  refine ⟨bounds_value init.1 init.2,fun t => (val t).1,a,b,ha,hb,sa,sb,?_,?_⟩
  · intro t
    have g : gameValue A ≤ mean (p t).y (fun j => mean x (fun i => A i j)) := by
      simpa using mean_mono (p t).y (optimal A).1
    rw [← mean_swap A] at g
    calc
      _ ≤ _ := g
      _ ≤ mean x (fun i => (p t).w+δ+(1-(p t).w)*(if P t i then 1 else 0)) := by
        apply mean_mono; intro i
        split
        · have h : mean (p t).y (A i) ≤ 1 := by simpa using mean_mono (p t).y (fun j => (hA i j).2)
          linarith
        · rename_i h
          simp only [mul_zero, add_zero]
          exact le_of_not_gt h
      _ = _ := mean_affine x _ _ _
  · intro t
    have g : mean (p t).x (fun i => mean y (A i)) ≤ gameValue A := by
      simpa using mean_mono (p t).x (optimal A).2
    rw [mean_swap A] at g
    calc
      _ = mean y (fun j => (p t).w-δ+(-(p t).w)*(if Q t j then 1 else 0)) := by
        rw [mean_affine]
        change (p t).w-δ-(p t).w*b t = (p t).w-δ+(-(p t).w)*b t
        ring
      _ ≤ _ := by
        apply mean_mono; intro j
        split
        · have h : 0 ≤ mean (p t).x (fun i => A i j) := by
            simpa using mean_mono (p t).x (fun i => (hA i j).1)
          linarith
        · rename_i h
          simp only [mul_zero, add_zero]
          exact le_of_not_gt h
      _ ≤ _ := g

#print axioms ideal_mass_bounds
end
end BinaryReduction.GridMasses
