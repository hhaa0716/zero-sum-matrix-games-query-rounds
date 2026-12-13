import Batch2History
import Batch2Ordinary

/-! Deterministic online rules by finite-dimensional duality on every
finite sample and compactness of the product of all history simplices. -/
namespace Batch2.Online
open Finset
open scoped Classical
noncomputable section
variable {I H A : Type} [Fintype I] [Nonempty I]

theorem compact_rules (loss : A → (H → I → ℝ) → ℝ) (u : ℝ)
    (hc : ∀ a, Continuous (loss a))
    (ha : ∀ a x y (p q : ℝ), p+q=1 →
      loss a (p • x + q • y) = p * loss a x + q * loss a y)
    (bayes : ∀ S : Finset A, ∀ μ : S → ℝ, Prob μ →
      ∃ z ∈ table H I, E μ (fun a => loss a.val z) ≤ u) :
    ∃ z ∈ table H I, ∀ a, loss a z ≤ u := by
  have cvx : Convex ℝ (table H I) := convex_pi (fun _ _ => convex_stdSimplex ℝ I)
  have cp : IsCompact (table H I) := isCompact_univ_pi (fun _ => isCompact_stdSimplex ℝ I)
  have ne : (table H I).Nonempty :=
    ⟨fun _ => Pi.single (Classical.arbitrary I) 1,
      fun _ _ => single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩
  let test := fun a => {z | loss a z ≤ u}
  have c (a : A) : IsClosed (test a) := isClosed_le (hc a) continuous_const
  have finite (S : Finset A) : (table H I ∩ ⋂ a ∈ S, test a).Nonempty := by
    by_cases empty : S = ∅
    · simpa [empty] using ne
    let a : S := ⟨_,(nonempty_iff_ne_empty.mpr empty).choose_spec⟩
    let f := fun z (μ : S → ℝ) => E μ (fun i => loss i.val z)
    have dom : (stdSimplex ℝ S).Nonempty := ⟨_,single_mem_stdSimplex ℝ a⟩
    have cz (μ : S → ℝ) : Continuous (fun z => f z μ) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hc i.val)
    have cm (z : H → I → ℝ) : Continuous (f z) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    have qz (μ : S → ℝ) : ConvexOn ℝ (table H I) (fun z => f z μ) := by
      refine ⟨cvx,?_⟩
      intro x _ y _ p q _ _ e
      apply le_of_eq
      simp only [f,E,smul_eq_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [ha i.val x y p q e]
      ring
    have qm (z : H → I → ℝ) : ConcaveOn ℝ (stdSimplex ℝ S) (f z) := by
      refine ⟨convex_stdSimplex ℝ S,?_⟩
      intro x _ y _ p q _ _ _
      apply le_of_eq
      simp only [f,E,smul_eq_mul,Pi.add_apply,Pi.smul_apply,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    obtain ⟨z,hz,μ,hμ,saddle⟩ := Sion.exists_isSaddlePointOn ne cvx cp
      (fun μ _ => (cz μ).continuousOn.lowerSemicontinuousOn)
      (fun μ _ => (qz μ).quasiconvexOn) (convex_stdSimplex ℝ S) dom (isCompact_stdSimplex ℝ S)
      (fun z _ => (cm z).continuousOn.upperSemicontinuousOn)
      (fun z _ => (qm z).quasiconcaveOn)
    obtain ⟨y,hy,e⟩ := bayes S μ hμ
    refine ⟨z,hz,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    let j : S := ⟨i,hi⟩
    have le := (saddle y hy (Pi.single j 1) (single_mem_stdSimplex ℝ j)).trans e
    change loss i z ≤ _
    simpa [f,E,Pi.single_apply,j] using le
  obtain ⟨z,hz,h⟩ := cp.inter_iInter_nonempty test c finite
  have q : ∀ a, z ∈ test a := Set.mem_iInter.mp h
  exact ⟨z,hz,q⟩

#print axioms compact_rules
end
end Batch2.Online

