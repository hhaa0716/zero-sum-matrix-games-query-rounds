import ManuscriptSampleSizes
import DensePotential
import DyadicParameters

namespace PaperChecks
open Finset Real Paper01 ColumnSampling Upper DensePotential
noncomputable section

/-- One event for every admissible vector, with an absolute sample-size bound. -/
theorem lemma22 {n : ℕ} [NeZero n] (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    {D δ ξ : ℝ} (hD : 1≤D) (hd : 0<δ) (hd1 : δ<1) (hf : 0<ξ) (hf1 : ξ<1) :
    ∃ N : ℕ, (N:ℝ) ≤ 2100*(D/δ)*((δ⁻¹)^2*(log (2*(n:ℝ)))^2 + log (2/(δ*ξ))) ∧
      failureMass N p (Covers A p D δ) ≤ ξ := by
  refine ⟨sampleSize n n D δ ξ,
    Full.ManuscriptSampleSizes.columns NeZero.one_le hD hd hd1.le hf hf1.le,?_⟩
  have e := column_sampling_explicit A hA p hp ht D δ ξ
    (lt_of_lt_of_le zero_lt_one hD) hd hf
  let f (N : ℕ) := failureMass N p (Covers A p D δ)
  change f (sampleSize (Fintype.card (Fin n)) (Fintype.card (Fin n)) D δ ξ) ≤ ξ at e
  rw [Fintype.card_fin] at e
  exact e

theorem lemma23 {n T : ℕ} [NeZero n] {θ : ℝ} (hθ : 0<θ)
    (K : ℕ → Set (Fin n → ℝ))
    (nested : ∀ t<T, K (t+1) ⊆ K t)
    (convex : ∀ t<T, Convex ℝ (K t))
    (prob : ∀ t≤T, ∀ v ∈ K t, (∀ j, 0≤v j) ∧ ∑ j, v j = 1)
    (p : ℕ → Fin n → ℝ) (member : ∀ t≤T, p t ∈ K t)
    (center : ∀ t<T, ∀ q ∈ K t, potential (potentialDepth n) (p t) ≤ potential (potentialDepth n) q) :
    let L := potentialDepth n
    let m := clippingExponent n θ
    let total := ∑ t ∈ range T, clipped m (1/(n:ℝ)) (p t) (p (t+1))
    total ≤ 2*((L:ℝ)+1)/((m:ℝ)-4) ∧ 2*((L:ℝ)+1)/((m:ℝ)-4) ≤ 8/θ := by
  let m := clippingExponent n θ
  let L := potentialDepth n
  let a := fun t => p (min t T)
  have e (t) (ht : t≤T) : a t=p t := by simp [a,min_eq_left ht]
  have v (t) := prob _ (min_le_right t T) _ (member _ (min_le_right _ _))
  have lo : 8≤m := clippingExponent_min n θ
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have gl : (2:ℝ)⁻¹ ^ L ≤ 1/(n:ℝ) := by
    rw [inv_pow,←one_div]
    exact potentialDepth_covers NeZero.one_le
  have bound := clipping_total (T:=T) _ a (fun t => (v t).1) (fun t => (v t).2)
    (by positivity : 0 < 1/(n:ℝ)) gl (by omega : 4 ≤ m)
  have minLine (i : ℕ) (hi : i<T) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      potential L (a i) ≤ potential L (fun j => a i j + t*(a (i+1) j - a i j)) := by
    rw [e i hi.le,e (i+1) hi]
    have y := convex i hi (member i hi.le) (nested i hi (member (i+1) hi))
      (sub_nonneg.mpr ht1) ht (sub_add_cancel _ _)
    apply center i hi
    convert y using 1
    ext j
    simp
    ring
  have u := bound minLine
  have sums : (∑ t ∈ range T, clipped m (1/(n:ℝ)) (a t) (a (t+1))) =
      ∑ t ∈ range T, clipped m (1/(n:ℝ)) (p t) (p (t+1)) := by
    refine sum_congr rfl fun t ht => ?_
    rw [e t (mem_range.mp ht).le,e (t+1) (mem_range.mp ht)]
  rw [sums,Nat.cast_sub (by omega : 4≤m),Nat.cast_ofNat,mul_comm] at u
  have mp : 0<(m:ℝ)-4 := sub_pos.mpr (by exact_mod_cast (show 4<m by omega))
  exact ⟨(le_div_iff₀ mp).mpr u,potential_charge_constant NeZero.one_le hθ⟩

#print axioms lemma22
#print axioms lemma23
end
end PaperChecks
