import DenseCenterParameters
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-! Existence and charging of the centers used when the final feasible
region in a dense trial is nonempty. The feasible sets are the manuscript's
inequalities on the rows already read, with the genuine probability simplex. -/

open scoped BigOperators
open Finset
namespace Paper01.DensePotential

variable {I J : Type*} [Fintype J]

def feasible (A : I → J → ℝ) (B : Finset I) (v : ℝ) : Set (J → ℝ) :=
  stdSimplex ℝ J ∩ {z | ∀ i ∈ B, ∑ j, A i j * z j ≤ v}

theorem center_exists (A : I → J → ℝ) (B : Finset I) (L : ℕ) (v : ℝ)
    (hne : (feasible A B v).Nonempty) :
    ∃ p ∈ feasible A B v, ∀ z ∈ feasible A B v, potential L p ≤ potential L z := by
  classical
  have hclosed : IsClosed {z : J → ℝ | ∀ i ∈ B, ∑ j, A i j * z j ≤ v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _hi =>
      isClosed_le (by fun_prop) continuous_const))
  have hc : IsCompact (feasible A B v) := (isCompact_stdSimplex ℝ J).inter_right hclosed
  have hcont : Continuous (potential (ι := J) L) := by
    unfold potential
    fun_prop
  exact hc.exists_isMinOn hne hcont.continuousOn

/-- A deterministic tie-breaking function of the feasible set alone. -/
noncomputable def selectCenter (L : ℕ) (S : Set (J → ℝ)) : J → ℝ := by
  classical
  exact if h : ∃ p ∈ S, ∀ z ∈ S, potential L p ≤ potential L z then h.choose else fun _ => 0

theorem selectCenter_spec (A : I → J → ℝ) (B : Finset I) (L : ℕ) (v : ℝ)
    (hne : (feasible A B v).Nonempty) :
    selectCenter L (feasible A B v) ∈ feasible A B v ∧ ∀ z ∈ feasible A B v,
      potential L (selectCenter L (feasible A B v)) ≤ potential L z := by
  classical
  have h := center_exists A B L v hne
  simpa only [selectCenter, dif_pos h] using h.choose_spec

/-- Knowing the sampled complete rows suffices to determine the center
even when the optimizer is not unique. -/
theorem selectCenter_known_rows (A A' : I → J → ℝ) (B : Finset I) (L : ℕ) (v : ℝ)
    (agree : ∀ i ∈ B, ∀ j, A i j = A' i j) :
    selectCenter L (feasible A B v) = selectCenter L (feasible A' B v) := by
  have he : feasible A B v = feasible A' B v := by
    ext z
    constructor
    · rintro ⟨hs, hz⟩
      exact ⟨hs,fun i hi => by simpa only [← agree i hi] using hz i hi⟩
    · rintro ⟨hs, hz⟩
      exact ⟨hs,fun i hi => by simpa only [agree i hi] using hz i hi⟩
  rw [he]

theorem feasible_segment {A : I → J → ℝ} {B : Finset I} {v : ℝ}
    {p q : J → ℝ} (hp : p ∈ feasible A B v) (hq : q ∈ feasible A B v)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (fun j => p j + t*(q j-p j)) ∈ feasible A B v := by
  have ha : 0 ≤ 1-t := by linarith
  have hs : (1-t) + t = 1 := by ring
  have hseg := (convex_stdSimplex ℝ J) hp.1 hq.1 ha ht hs
  have eq : (fun j => p j + t*(q j-p j)) = (1-t) • p + t • q := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨eq ▸ hseg, ?_⟩
  intro i hi
  have eqsum : ∑ j, A i j * (p j + t * (q j - p j)) =
      (1-t)*(∑ j, A i j * p j) + t*(∑ j, A i j * q j) := by
    rw [mul_sum, mul_sum, ←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change ∑ j, A i j * (p j + t * (q j - p j)) ≤ v
  rw [eqsum]
  have h₁ := mul_le_mul_of_nonneg_left (hp.2 i hi) ha
  have h₂ := mul_le_mul_of_nonneg_left (hq.2 i hi) ht
  linarith

theorem nested_center_charges (A : I → J → ℝ) (B : ℕ → Finset I) (v : ℝ)
    {T L m : ℕ} (b : ℝ) (hb : 0 < b) (hgrid : (2:ℝ)⁻¹ ^ L ≤ b) (hm : 4 ≤ m)
    (hnest : ∀ t < T, B t ⊆ B (t+1)) (hlast : (feasible A (B T) v).Nonempty) :
    ∃ p : ℕ → J → ℝ,
      (∀ t ≤ T, p t ∈ feasible A (B t) v ∧
        ∀ z ∈ feasible A (B t) v, potential L (p t) ≤ potential L z) ∧
      ((m-4 : ℕ):ℝ) * ∑ i ∈ range T, clipped m b (p i) (p (i+1)) ≤ 2*((L:ℝ)+1) := by
  classical
  have mono : Monotone (fun t => B (min t T)) := by
    apply monotone_nat_of_le_succ
    intro t
    by_cases h : t < T
    · simpa [min_eq_left h.le, min_eq_left (by omega : t+1 ≤ T)] using hnest t h
    · simp [min_eq_right (by omega : T ≤ t), min_eq_right (by omega : T ≤ t+1)]
  have hne (t : ℕ) : (feasible A (B (min t T)) v).Nonempty := by
    obtain ⟨q,hq⟩ := hlast
    refine ⟨q,hq.1,fun i hi => hq.2 i ?_⟩
    have hinc := mono (show min t T ≤ T by omega)
    change B (min (min t T) T) ⊆ B (min T T) at hinc
    rw [min_eq_left (min_le_right t T), min_self] at hinc
    exact hinc hi
  choose p hp hopt using fun t => center_exists A _ L v (hne t)
  refine ⟨p, ?_, ?_⟩
  · intro t ht
    simpa only [min_eq_left ht] using And.intro (hp t) (hopt t)
  · apply clipping_total b p (fun t => (hp t).1.1) (fun t => (hp t).1.2) hb hgrid hm
    intro t ht u hu hu'
    apply hopt
    apply feasible_segment (hp t) _ hu hu'
    exact ⟨(hp (t+1)).1, fun i hi => (hp (t+1)).2 i (mono (Nat.le_succ t) hi)⟩

#print axioms nested_center_charges

/-- The manuscript's entire center-charge statement with no optimizer or
threshold-count hypothesis. Nested known rows and nonemptiness at the final
step suffice, including when the sets and centers depend on earlier answers. -/
theorem paper_centers_charges {n T : ℕ} (hn : 1 ≤ n)
    (A : I → Fin n → ℝ) (B : ℕ → Finset I) (v a : ℝ) (ha : 0 < a)
    (hnest : ∀ t < T, B t ⊆ B (t+1)) (hlast : (feasible A (B T) v).Nonempty) :
    ∃ p : ℕ → Fin n → ℝ,
      (∀ t ≤ T, p t ∈ feasible A (B t) v ∧ ∀ z ∈ feasible A (B t) v,
        potential (Upper.potentialDepth n) (p t) ≤ potential (Upper.potentialDepth n) z) ∧
      ∑ i ∈ range T, clipped (Upper.clippingExponent n a) (1/(n:ℝ)) (p i) (p (i+1)) ≤ 8/a := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm8 := Upper.clippingExponent_min n a
  have hm : 4 ≤ Upper.clippingExponent n a := by omega
  have hgrid : (2:ℝ)⁻¹ ^ Upper.potentialDepth n ≤ 1/(n:ℝ) := by
    simpa only [one_div, inv_pow] using Upper.potentialDepth_covers hn
  obtain ⟨p, hp, htotal⟩ := nested_center_charges A B v (1/(n:ℝ))
    (by positivity) hgrid hm hnest hlast
  refine ⟨p, hp, le_trans ?_ (Upper.potential_charge_constant hn ha)⟩
  rw [Nat.cast_sub hm, Nat.cast_ofNat] at htotal
  have hm' : (4:ℝ) < (Upper.clippingExponent n a : ℝ) :=
    by exact_mod_cast (by omega : 4 < Upper.clippingExponent n a)
  exact (le_div_iff₀ (by linarith)).mpr (by simpa only [mul_comm] using htotal)

#print axioms paper_centers_charges

/-- The same estimate holds for *every* sequence of centers selected by the
algorithm from its histories. Values of the sequence after the trial ends
carry no assumptions. -/
theorem actual_centers_charge {n T : ℕ} (hn : 1 ≤ n)
    (A : I → Fin n → ℝ) (B : ℕ → Finset I) (v a : ℝ) (ha : 0 < a)
    (p : ℕ → Fin n → ℝ) (hnest : ∀ t < T, B t ⊆ B (t+1))
    (hcent : ∀ t ≤ T, p t ∈ feasible A (B t) v ∧ ∀ z ∈ feasible A (B t) v,
      potential (Upper.potentialDepth n) (p t) ≤ potential (Upper.potentialDepth n) z) :
    ∑ i ∈ range T, clipped (Upper.clippingExponent n a) (1/(n:ℝ)) (p i) (p (i+1)) ≤ 8/a := by
  let q t := p (min t T)
  have actual (t : ℕ) := hcent (min t T) (min_le_right _ _)
  have bound := clipping_total_for_precision (T := T) hn a ha q
    (fun t => (actual t).1.1.1) (fun t => (actual t).1.1.2) (by
      intro i hi u hu hu'
      have hi' : i+1 ≤ T := by omega
      simp only [q, min_eq_left hi.le, min_eq_left hi']
      apply (hcent i hi.le).2
      apply feasible_segment (hcent i hi.le).1 _ hu hu'
      exact ⟨(hcent (i+1) hi').1.1,fun r hr => (hcent (i+1) hi').1.2 r (hnest i hi hr)⟩)
  refine le_trans (le_of_eq (sum_congr rfl (fun i hi => ?_))) bound
  have hi' := mem_range.mp hi
  simp only [q, min_eq_left hi'.le, min_eq_left (by omega : i+1 ≤ T)]

#print axioms actual_centers_charge

end Paper01.DensePotential
