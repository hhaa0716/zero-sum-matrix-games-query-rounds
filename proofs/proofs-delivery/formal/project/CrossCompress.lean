import SamplingNet
import GameAlternative
import IntervalSolver

/-! Simultaneously find two short empirical security strategies by looking
only at the observed restricted game. No sampling of the ambient matrix is
used to find them. The two witnesses can be chosen by exhaustive local search. -/

namespace BinaryReduction.CrossCompress

open Finset Paper01.Upper.IntervalSolver Paper01.SamplingNet
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private theorem security_pair (A : I → J → ℝ) :
    ∃ x : Mix I, ∃ y : Mix J, lower A x (gameValue A) ∧ upper A y (gameValue A) := by
  classical
  have ne : (stdSimplex ℝ J).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary J)⟩
  obtain ⟨y,hy,x,hx,hrow,hcol⟩ := Paper01.GameAlternative.restricted_saddle A (stdSimplex ℝ J)
    ne (convex_stdSimplex ℝ J) (isCompact_stdSimplex ℝ J)
  let w := Paper01.GameAlternative.pay A y x
  have hl : lower A ⟨x,hx⟩ w := by
    intro j
    calc
      w ≤ Paper01.GameAlternative.pay A (Pi.single j 1) x := hcol _ (single_mem_stdSimplex ℝ j)
      _ = ∑ i, A i j * x i := by
        rw [Paper01.GameAlternative.pay_swap]
        simp [Paper01.GameAlternative.dot_apply, Pi.single_apply]
      _ = mean ⟨x,hx⟩ (fun i => A i j) := sum_congr rfl (fun _ _ => mul_comm ..)
  have hu : upper A ⟨y,hy⟩ w := by
    intro i
    exact (sum_congr rfl (fun j _ => mul_comm (y j) (A i j))).le.trans (hrow i)
  have hval := bounds_value hl hu
  have hw : w = gameValue A := le_antisymm hval.1 hval.2
  exact ⟨⟨x,hx⟩, ⟨y,hy⟩, hw ▸ hl, hw ▸ hu⟩

/-- This list length works simultaneously for both players even when their
restricted subgames, and thus their actual action counts, vary with history. -/
noncomputable def supportSize (n : ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.log (4 * (n : ℝ)) / (2 * δ ^ 2)⌉₊

theorem supportSize_pos {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    0 < supportSize n δ := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (4 * (n : ℝ)) := Real.log_pos (by linarith)
  exact Nat.ceil_pos.mpr (div_pos hlog (by positivity))

theorem supportSize_lt {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (supportSize n δ : ℝ) < Real.log (4 * (n : ℝ)) / (2 * δ^2) + 1 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (4 * (n : ℝ)) := Real.log_pos (by linarith)
  exact Nat.ceil_lt_add_one (div_nonneg hlog.le (by positivity))

private theorem log_budget {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) {δ : ℝ}
    (hδ : 0 < δ) :
    Real.log (4 * (m : ℝ)) ≤ 2 * (supportSize n δ : ℝ) * δ^2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hlog := Real.log_le_log (show 0 < 4 * (m : ℝ) by positivity)
      (show 4 * (m : ℝ) ≤ 4 * n by linarith)
  have hc : Real.log (4*(n:ℝ)) / (2*δ^2) ≤ (supportSize n δ : ℝ) := Nat.le_ceil _
  have := (div_le_iff₀ (by positivity)).mp hc
  linarith

/-- Stronger than a small-gap pair: each side approximates the same central
value of the restricted matrix to one copy of δ on all local opponents. -/
theorem restricted_witnesses (A : I → J → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc 0 1)
    {n : ℕ} (hI : Fintype.card I ≤ n) (hJ : Fintype.card J ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let k := supportSize n δ
    ∃ a : Fin k → I, ∃ b : Fin k → J,
      (∀ j, gameValue A - δ < empirical (fun i => A i j) a) ∧
      (∀ i, empirical (A i) b < gameValue A + δ) := by
  let k := supportSize n δ
  have hk : 0 < k := supportSize_pos (Fintype.card_pos.trans_le hI) hδ
  obtain ⟨x,y,hx,hy⟩ := security_pair A
  obtain ⟨a, ha⟩ := finite_weight_net x.val x.property.1 x.property.2 (fun j i => A i j)
    0 1 δ zero_lt_one hδ.le (by simpa using fun j i => unit i j) hk
    (by simpa [k] using log_budget Fintype.card_pos hJ hδ)
  obtain ⟨b, hb⟩ := finite_weight_net y.val y.property.1 y.property.2 A
    0 1 δ zero_lt_one hδ.le (by simpa using unit) hk
    (by simpa [k] using log_budget Fintype.card_pos hI hδ)
  refine ⟨a,b,fun j => ?_, fun i => ?_⟩
  · have hs := hx j
    have he := (abs_lt.mp (ha j)).1
    unfold mean at hs
    unfold empirical
    linarith
  · have hs := hy i
    have he := (abs_lt.mp (hb i)).2
    unfold mean at hs
    unfold empirical
    linarith

/-- In ambient-action notation the witnesses use only the marked actions, and
their local inequalities omit all rows and columns outside the queried rectangle. -/
theorem on_rectangle {n : ℕ} (A : Fin n → Fin n → ℝ)
    (unit : ∀ i j, A i j ∈ Set.Icc 0 1) (U V : Finset (Fin n))
    (hU : U.Nonempty) (hV : V.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    let k := supportSize n δ
    let w := gameValue (fun (i : U) (j : V) => A i j)
    ∃ a b : Fin k → Fin n,
      (∀ t, a t ∈ U) ∧ (∀ t, b t ∈ V) ∧
      (∀ j ∈ V, w - δ < empirical (fun i => A i j) a) ∧
      (∀ i ∈ U, empirical (A i) b < w + δ) := by
  have : Nonempty U := hU.to_subtype
  have : Nonempty V := hV.to_subtype
  have hUI : Fintype.card U ≤ n := by simpa using U.card_le_univ
  have hVJ : Fintype.card V ≤ n := by simpa using V.card_le_univ
  obtain ⟨a,b,ha,hb⟩ := restricted_witnesses (fun (i : U) (j : V) => A i j)
    (fun i j => unit i j) hUI hVJ hδ
  exact ⟨fun t => (a t).val, fun t => (b t).val, fun t => (a t).property,
    fun t => (b t).property, fun j hj => ha ⟨j,hj⟩, fun i hi => hb ⟨i,hi⟩⟩

#print axioms restricted_witnesses
#print axioms on_rectangle
end BinaryReduction.CrossCompress
