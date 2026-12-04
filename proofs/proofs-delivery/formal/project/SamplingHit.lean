import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The finite product law for independent samples and a simultaneous hitting
bound for any finite list of threshold tests, including overlaps. -/

namespace Paper01.SamplingHit

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Weight of a draw with replacement from `p`, in order. -/
noncomputable def drawWeight (p : I → ℝ) {N : ℕ} (w : Fin N → I) : ℝ :=
  ∏ i, p (w i)

omit [DecidableEq I] in
theorem drawWeight_total (p : I → ℝ) (hp : ∑ i, p i = 1) (N : ℕ) :
    ∑ w : Fin N → I, drawWeight p w = 1 := by
  simpa [drawWeight, hp] using (Fintype.sum_pow p N).symm

/-- Event that no sample falls in a fixed test set. -/
def miss (N : ℕ) (S : Finset I) : Finset (Fin N → I) :=
  Fintype.piFinset (fun _ => Sᶜ)

theorem mem_miss {N : ℕ} {S : Finset I} {w : Fin N → I} :
    w ∈ miss N S ↔ ∀ i, w i ∉ S := by simp [miss]

theorem miss_exact (N : ℕ) (p : I → ℝ) (hp : ∑ i, p i = 1) (S : Finset I) :
    ∑ w ∈ miss N S, drawWeight p w = (1 - ∑ i ∈ S, p i)^N := by
  simp only [miss, drawWeight]
  rw [← Finset.sum_pow' (Sᶜ) p N]
  have ht := Finset.sum_add_sum_compl S p
  rw [hp] at ht
  congr 1
  linarith

/-- Failure means that at least one member of a finite family is missed by
the sample. The sample distribution has total mass one by `drawWeight_total`. -/
theorem any_miss_le {T : Type*} [DecidableEq T] (F : Finset T) (test : T → Finset I)
    (N : ℕ) (p : I → ℝ) (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 ≤ p i)
    (a : ℝ) (heavy : ∀ t ∈ F, a ≤ ∑ i ∈ test t, p i) :
    ∑ w ∈ F.biUnion (fun t => miss N (test t)), drawWeight p w ≤
      (F.card : ℝ) * Real.exp (-(N:ℝ) * a) := by
  classical
  let E := fun t => miss N (test t)
  let weight := fun w : Fin N → I => drawWeight p w
  have nonneg (w) : 0 ≤ weight w := Finset.prod_nonneg (fun i _ => hpos (w i))
  have bound (t) (ht : t ∈ F) : ∑ w ∈ E t, weight w ≤ Real.exp (-(N:ℝ) * a) := by
    change ∑ w ∈ miss N (test t), drawWeight p w ≤ _
    rw [miss_exact N p hp]
    have hfull := Finset.sum_add_sum_compl (test t) p
    rw [hp] at hfull
    have hmass : 0 ≤ 1 - ∑ i ∈ test t, p i := by
      have := Finset.sum_nonneg (s := (test t)ᶜ) (fun i _ => hpos i)
      linarith
    have expb : 1 - ∑ i ∈ test t, p i ≤ Real.exp (-a) := by
      have := Real.add_one_le_exp (-a)
      linarith [heavy t ht]
    calc
      _ ≤ (Real.exp (-a))^N := pow_le_pow_left₀ hmass expb N
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  change ∑ w ∈ F.biUnion E, weight w ≤ _
  calc
    _ = ∑ w, if w ∈ F.biUnion E then weight w else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ ≤ ∑ w, ∑ t ∈ F, if w ∈ E t then weight w else 0 := by
      refine Finset.sum_le_sum (fun w _ => ?_)
      have hn (t : T) (_ : t ∈ F) : 0 ≤ (if w ∈ E t then weight w else 0) := by
        split <;> simp_all
      split_ifs with h
      · obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp h
        simpa [he] using (Finset.single_le_sum hn ht)
      · exact Finset.sum_nonneg hn
    _ = ∑ t ∈ F, ∑ w ∈ E t, weight w := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter]; simp
    _ ≤ ∑ _t ∈ F, Real.exp (-(N:ℝ) * a) := Finset.sum_le_sum bound
    _ = _ := by simp

/-- Solving the exponential tail bound gives the familiar logarithmic sample
budget. It works for any finite family satisfying the positive threshold. -/
theorem any_miss_le_failure {T : Type*} [DecidableEq T] (F : Finset T) (test : T → Finset I)
    (N : ℕ) (p : I → ℝ) (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 ≤ p i)
    (a ξ : ℝ) (hξ : 0 < ξ) (hF : 0 < F.card)
    (heavy : ∀ t ∈ F, a ≤ ∑ i ∈ test t, p i)
    (sample : Real.log (F.card:ℝ) - Real.log ξ ≤ (N:ℝ) * a) :
    ∑ w ∈ F.biUnion (fun t => miss N (test t)), drawWeight p w ≤ ξ := by
  apply (any_miss_le F test N p hp hpos a heavy).trans
  have hcard : (0:ℝ) < F.card := by exact_mod_cast hF
  calc
    (F.card:ℝ) * Real.exp (-(N:ℝ) * a)
      = Real.exp (Real.log F.card + -(N:ℝ) * a) := by rw [Real.exp_add, Real.exp_log hcard]
    _ ≤ Real.exp (Real.log ξ) := Real.exp_le_exp.mpr (by linarith)
    _ = ξ := Real.exp_log hξ

#print axioms any_miss_le_failure

end Paper01.SamplingHit

