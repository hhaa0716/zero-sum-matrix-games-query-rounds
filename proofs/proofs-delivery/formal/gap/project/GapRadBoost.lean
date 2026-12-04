import GapRadHinge
import SamplingHit

/-! A union of independent pools yields exponentially small failure:
the combined pool can reuse the common weights of whichever constituent
pool already fits every dominated measure. -/
namespace Paper01.GapRad
open Finset
open scoped Classical

def Fits {I J K : Type*} [Fintype J] [Fintype K]
    (A : I → J → ℝ) (cap : J → ℝ) (δ : ℝ) (s : K → J) : Prop :=
  ∀ u : J → ℝ, (∀ j, 0 ≤ u j ∧ u j ≤ cap j) →
    ∃ w : K → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = ∑ j, u j ∧
      ∀ i, |(∑ j, u j * A i j) - ∑ a, w a * A i (s a)| ≤ δ

/-- Extend the weights of one pool by zero on every other pool. -/
theorem fits_union {I J K H : Type*} [Fintype J] [Fintype K] [Fintype H]
    (A : I → J → ℝ) (cap : J → ℝ) (δ : ℝ) (s : H → K → J) (h : H)
    (good : Fits A cap δ (s h)) : Fits A cap δ (fun q : H × K => s q.1 q.2) := by
  classical
  intro u hu
  obtain ⟨w, hw, hm, herr⟩ := good u hu
  refine ⟨fun q => if q.1 = h then w q.2 else 0, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.1 = h <;> simp [hj, hw]
  · simpa [Fintype.sum_prod_type, Finset.sum_ite_irrel] using hm
  · intro i
    simpa [Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel] using herr i

theorem fits_amplified {I J K Ω : Type*} [Fintype J] [Fintype K] [Fintype Ω]
    (A : I → J → ℝ) (cap : J → ℝ) (δ : ℝ) (s : Ω → K → J)
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1) (a : ℝ)
    (single_pool : (∑ w ∈ univ.filter (fun w => ¬Fits A cap δ (s w)), p w) ≤ a)
    (k : ℕ) :
    (∑ t ∈ univ.filter (fun t : Fin k → Ω =>
      ¬Fits A cap δ (fun q : Fin k × K => s (t q.1) q.2)),
      Paper01.SamplingHit.drawWeight p t) ≤ a^k := by
  classical
  let G := univ.filter (fun w => Fits A cap δ (s w))
  have hc : Gᶜ = univ.filter (fun w => ¬Fits A cap δ (s w)) := by ext w; simp [G]
  have split := sum_add_sum_compl G p
  rw [h1] at split
  have low : 0 ≤ (∑ w ∈ Gᶜ, p w) := sum_nonneg fun w _ => hp w
  have fail := single_pool
  rw [←hc] at fail
  have inc : univ.filter (fun t : Fin k → Ω =>
      ¬Fits A cap δ (fun q : Fin k × K => s (t q.1) q.2)) ⊆
      Paper01.SamplingHit.miss k G := by
    intro t ht
    apply Paper01.SamplingHit.mem_miss.mpr
    intro l hl
    have ok : Fits A cap δ (s (t l)) := (mem_filter.mp hl).2
    exact (mem_filter.mp ht).2 (fits_union A cap δ (fun g => s (t g)) l ok)
  calc
    _ ≤ ∑ t ∈ Paper01.SamplingHit.miss k G, Paper01.SamplingHit.drawWeight p t :=
      sum_le_sum_of_subset_of_nonneg inc (fun t _ _ => prod_nonneg fun g _ => hp (t g))
    _ = (1 - ∑ w ∈ G, p w)^k := Paper01.SamplingHit.miss_exact k p h1 G
    _ = (∑ w ∈ Gᶜ, p w)^k := by congr 1; linarith
    _ ≤ a^k := pow_le_pow_left₀ low fail k

#print axioms fits_amplified
end Paper01.GapRad
