import RectOneBatchBudget
import RectValueOriginal
import ExtensionCheck.RectOneBatchLimit

/-! Appendix K.3. The optimal expected budget is an infimum over arbitrary
one-batch rules on private probability spaces, even when no minimizer exists. -/
namespace Paper01.ExtensionCheck.RectValueOptimal
open RectOneBatchBudget
open Filter
open scoped Topology
noncomputable section

theorem infimum_ratio (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (N M : ℕ → ℕ) (s : ℕ → ℝ) (cost : ℕ → Set ℝ)
    (hN : Tendsto N atTop atTop) (hM : Tendsto M atTop atTop) (hs : Tendsto s atTop (𝓝 0))
    (upper : ∀ i, p*((N i:ℝ)*M i) ∈ cost i) (bounded : ∀ i, BddBelow (cost i))
    (lower : ∀ i K a b, 0<K → N i=a+K+1 → M i=b+K+2 → s i*(2*(K:ℝ)+1)^2<1 →
      ∀ q ∈ cost i, p*a*b ≤ (a:ℝ)*(b ⌈/⌉ K) + q) :
    Tendsto (fun i => sInf (cost i) / ((N i:ℝ)*M i)) atTop (𝓝 p) := by
  apply RectOneBatchLimit.value_ratio hp hp' N M s _ hN hM hs
    (Eventually.of_forall (fun i => csInf_le (bounded i) (upper i)))
  intro i K a b hK eN eM hsep
  apply sub_le_iff_le_add'.mp
  apply le_csInf ⟨_, upper i⟩
  intro q hq
  exact sub_le_iff_le_add'.mpr (lower i K a b hK eN eM hsep q hq)

theorem finite {N M : ℕ} [NeZero N] [NeZero M] {p s q : ℝ} (D : Promise)
    (a b K : ℕ) (hK : 0<K) (eN : N=a+K+1) (eM : M=b+K+2)
    (hs : s*(2*(K:ℝ)+1)^2<1) (h : Feasible D .value N M p s q) :
    p*a*b ≤ (a:ℝ)*(b ⌈/⌉ K) + q := by
  obtain ⟨Ω,ms,μ,hμ,ask,out,t,ht,hi,hq,win⟩ := h
  let er := Fintype.equivFinOfCardEq ((RectValueOriginal.dimensions a b K).1.trans eN.symm)
  let ec := Fintype.equivFinOfCardEq ((RectValueOriginal.dimensions a b K).2.trans eM.symm)
  apply RectValueOriginal.reindexed_lower μ a b K hK er ec s p q hs ask
    (fun w tr => (out w tr).value) t ht _ hi hq
  intro A hA
  exact win A (binary_allowed D A hA)

/-- Optimal expected entry cost for value-only estimation, for each matrix
promise. The infimum ranges over actual randomized algorithms and finite
rectangular games. No attainment of the infimum is required. -/
theorem vanishing (D : Promise) (p : unitInterval) (N M : ℕ → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] (s : ℕ → ℝ)
    (hN : Tendsto N atTop atTop) (hM : Tendsto M atTop atTop)
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ i, 0 ≤ s i) :
    Tendsto (fun i => optimum D .value (N i) (M i) p (s i) / ((N i:ℝ)*M i)) atTop (𝓝 (p:ℝ)) := by
  apply infimum_ratio p p.property.1 p.property.2 N M s (fun i => budgets D .value (N i) (M i) p (s i))
    hN hM hs (fun i => full_read D .value (N i) (M i) p (s i) (hs0 i))
  · exact fun i => bdd_below D .value (N i) (M i) p (s i)
  · intro i K a b hK eN eM hsep q hq
    exact finite D a b K hK eN eM hsep hq

#print axioms vanishing
end
end Paper01.ExtensionCheck.RectValueOptimal
