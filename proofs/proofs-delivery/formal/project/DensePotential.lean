import HingeOptimality
import DyadicCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The clipped mass and the piecewise-linear center potential in §3.
The local estimate derives its first-order condition from the minimum on
the segment to the next center, and counts thresholds on the finite grid. -/

open scoped BigOperators
open Finset Paper01.Upper
namespace Paper01.DensePotential

noncomputable def residual (p q θ : ℝ) : ℝ :=
  max (q - θ) 0 - max (p - θ) 0 - hingeSlope p q θ

theorem residual_nonneg (p q θ : ℝ) : 0 ≤ residual p q θ := by
  unfold residual hingeSlope
  split_ifs with h he
  · rw [max_eq_left (by linarith : 0 ≤ p - θ)]
    have := le_max_left (q - θ) 0
    linarith
  · subst p
    simp
  · rw [max_eq_right (by linarith : p - θ ≤ 0)]
    simp

theorem residual_above (p q θ : ℝ) (hpθ : p < θ) (hθq : θ ≤ q/2) (hq : 0 ≤ q) :
    q/2 ≤ residual p q θ := by
  rw [residual, hingeSlope, if_neg (by linarith), if_neg (by linarith),
    max_eq_right (by linarith : p - θ ≤ 0), max_eq_left (by linarith : 0 ≤ q - θ)]
  linarith

noncomputable def potential {ι : Type*} [Fintype ι] (L : ℕ) (p : ι → ℝ) : ℝ :=
  ∑ j, ∑ h ∈ range (L+1), max (p j - (2:ℝ)⁻¹ ^ h) 0

noncomputable def clipped {ι : Type*} [Fintype ι] (m : ℕ) (b : ℝ) (p q : ι → ℝ) : ℝ :=
  ∑ j, max (q j - (2:ℝ)^m * ((p j + b)/2)) 0

theorem residual_dimension {L m : ℕ} {p q b : ℝ}
    (hp : 0 ≤ p) (hb : 0 < b) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hgrid : (2:ℝ)⁻¹ ^ L ≤ b) (hm : 4 ≤ m) :
    ((m-4 : ℕ):ℝ) * max (q - (2:ℝ)^m * ((p+b)/2)) 0 ≤
      2 * ∑ h ∈ range (L+1), residual p q ((2:ℝ)⁻¹ ^ h) := by
  classical
  by_cases heavy : (2:ℝ)^m * ((p+b)/2) < q
  · let S := (range (L+1)).filter (fun h =>
        max p b < (2:ℝ)⁻¹ ^ h ∧ (2:ℝ)⁻¹ ^ h ≤ q/2)
    have hc : ((m-4 : ℕ):ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast dyadic_threshold_count hp hb hq1 hgrid hm heavy
    have hsum : (S.card : ℝ) * (q/2) ≤ ∑ h ∈ range (L+1), residual p q ((2:ℝ)⁻¹ ^ h) := by
      calc
        _ = ∑ _h ∈ S, q/2 := by simp
        _ ≤ ∑ h ∈ S, residual p q ((2:ℝ)⁻¹ ^ h) := by
          refine sum_le_sum (fun h hh => ?_)
          have hh' := (mem_filter.mp hh).2
          exact residual_above _ _ _ ((le_max_left p b).trans_lt hh'.1) hh'.2 hq0
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => residual_nonneg _ _ _)
    rw [max_eq_left (by linarith : 0 ≤ q - (2:ℝ)^m * ((p+b)/2))]
    have hcl : q - (2:ℝ)^m * ((p+b)/2) ≤ q := by
      have hpos : 0 ≤ (2:ℝ)^m * ((p+b)/2) := by positivity
      linarith
    calc
      _ ≤ ((m-4 : ℕ):ℝ) * q := mul_le_mul_of_nonneg_left hcl (by positivity)
      _ ≤ (S.card:ℝ) * q := mul_le_mul_of_nonneg_right hc hq0
      _ ≤ _ := by linarith
  · rw [max_eq_right (by linarith : q - (2:ℝ)^m * ((p+b)/2) ≤ 0), mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => residual_nonneg _ _ _))

theorem clipping_charge {ι : Type*} [Fintype ι] {L m : ℕ}
    (b : ℝ) (p q : ι → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hb : 0 < b) (hq : ∀ j, q j ∈ Set.Icc (0:ℝ) 1)
    (hgrid : (2:ℝ)⁻¹ ^ L ≤ b) (hm : 4 ≤ m)
    (hmin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      potential L p ≤ potential L (fun j => p j + t*(q j-p j))) :
    ((m-4 : ℕ):ℝ) * clipped m b p q ≤ 2*(potential L q - potential L p) := by
  classical
  let θ := fun h : Fin (L+1) => (2:ℝ)⁻¹ ^ (h:ℕ)
  have hgrad := hingeSlope_nonneg_of_min
    (fun x : ι × Fin (L+1) => p x.1)
    (fun x : ι × Fin (L+1) => q x.1)
    (fun x : ι × Fin (L+1) => θ x.2) (by
      intro t ht ht'
      simpa only [Fintype.sum_prod_type, θ, potential, ← Fin.sum_univ_eq_sum_range] using hmin t ht ht')
  have hgrad' : 0 ≤ ∑ j, ∑ h ∈ range (L+1), hingeSlope (p j) (q j) ((2:ℝ)⁻¹ ^ h) := by
    simpa only [Fintype.sum_prod_type, θ, ← Fin.sum_univ_eq_sum_range] using hgrad
  have hbound := sum_le_sum (s := (univ : Finset ι)) (fun j _ =>
    residual_dimension (hp j) hb (hq j).1 (hq j).2 hgrid hm)
  simp only [←mul_sum] at hbound
  simp only [residual, sum_sub_distrib] at hbound
  unfold clipped potential
  linarith

theorem potential_nonneg {ι : Type*} [Fintype ι] (L : ℕ) (p : ι → ℝ) :
    0 ≤ potential L p :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => le_max_right _ _))

theorem potential_le {ι : Type*} [Fintype ι] (L : ℕ) (p : ι → ℝ)
    (hn : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) :
    potential L p ≤ (L:ℝ)+1 := by
  calc
    _ ≤ ∑ j, ∑ _h ∈ range (L+1), p j := sum_le_sum (fun j _ => sum_le_sum (fun h _ =>
      max_le (sub_le_self _ (by positivity)) (hn j)))
    _ = _ := by simp [← mul_sum, ht]

theorem clipping_total {ι : Type*} [Fintype ι] {L m T : ℕ} (b : ℝ)
    (p : ℕ → ι → ℝ) (hn : ∀ t j, 0 ≤ p t j) (ht : ∀ t, ∑ j, p t j = 1)
    (hb : 0 < b) (hgrid : (2:ℝ)⁻¹ ^ L ≤ b) (hm : 4 ≤ m)
    (hmin : ∀ i < T, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → potential L (p i) ≤
      potential L (fun j => p i j + t*(p (i+1) j - p i j))) :
    ((m-4 : ℕ):ℝ) * ∑ i ∈ range T, clipped m b (p i) (p (i+1)) ≤ 2*((L:ℝ)+1) := by
  have hfixed (i : ℕ) (hi : i ∈ range T) :=
    clipping_charge b (p i) (p (i+1)) (hn i) hb (fun j => ⟨hn _ j, by
      rw [← ht (i+1)]
      exact single_le_sum (fun j' _ => hn _ j') (mem_univ j)⟩)
      hgrid hm (hmin i (mem_range.mp hi))
  have hsum := sum_le_sum hfixed
  simp only [←mul_sum] at hsum
  rw [sum_range_sub (fun i => potential L (p i))] at hsum
  have h0 := potential_nonneg L (p 0)
  have hT := potential_le L (p T) (hn T) (ht T)
  linarith

#print axioms clipping_total

end Paper01.DensePotential
