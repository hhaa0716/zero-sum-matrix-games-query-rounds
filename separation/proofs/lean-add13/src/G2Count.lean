import G7General
namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
open Finset Batch2
open scoped Classical
noncomputable section
universe u
variable {n : ℕ} {ε Q : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace RowSearch
def blank (n : ℕ) : Bi n := liftA (fun _ _ => 0)
def spike (i : Fin n) : Bi n := liftA (fun j _ => if j=i then 1 else 0)

theorem blank_ok : bounded (blank n) := by
  apply liftOk
  exact fun _ _ => Or.inl rfl

theorem spike_ok (i : Fin n) : bounded (spike i) := by
  apply liftOk
  intro j _
  by_cases h : j=i <;> simp [h]

theorem miss (a : Rule (Cell n) (ℚ × ℚ)) (i : Fin n) (k : ℕ)
    (absent : ∀ c ∈ addresses (Adaptive.run a (fun _ => blank n) k), c.1 ≠ i) :
    Adaptive.run a (fun _ => blank n) k = Adaptive.run a (fun _ => spike i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Adaptive.run, addresses] at absent
    have same := ih (fun c hc => absent c (mem_union_left _ hc))
    rw [Adaptive.run, Adaptive.run, ←same]
    congr 1
    apply List.map_congr_left
    intro c hc
    have u := absent c (mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨(c, blank n c),List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩)))
    simp [blank,liftA,spike,u]

/-- Stabilization is pointwise. Take a common finite time only on one tape
    and only across the finitely many inputs used for this lower bound. -/
theorem on_tape (a : Rule (Cell n) (ℚ × ℚ)) (out : Report n → Mix (Fin n))
    (Y : Bi n → Mix (Fin n)) (C : ℝ) (win : Fin n → Prop)
    (he : ε < 1)
    (z : ∃ t, ∀ k, t ≤ k → let l := Adaptive.run a (fun _ => blank n) k
      out l = Y (blank n) ∧ ((addresses l).card:ℝ) = C)
    (v : ∀ i, ∃ t, ∀ k, t ≤ k → out (Adaptive.run a (fun _ => spike i) k) = Y (spike i))
    (pay : ∀ i, win i → 1-ε ≤ (Y (spike i)).val i) :
    (∑ i, if win i then (1:ℝ) else 0) ≤ C+1/(1-ε) := by
  obtain ⟨t,h⟩ := z
  choose times ht using v
  let k := max t (univ.sup times)
  let l := Adaptive.run a (fun _ => blank n) k
  let S := (addresses l).image Prod.fst
  let x := Y (blank n)
  have m := h k (le_max_left _ _)
  have B (i : Fin n) (hi : i ∉ S) (w : win i) : 1-ε ≤ x.val i := by
    have e := miss a i k (fun c hc heq => hi (mem_image.mpr ⟨c,hc,heq⟩))
    have u : x = Y (spike i) :=
      m.1.symm.trans ((congrArg out e).trans
        (ht i k (le_trans (le_sup (f:=times) (mem_univ i)) (le_max_right ..))))
    rw [u]
    exact pay i w
  have p : 0 < 1-ε := by linarith
  have b : (S.card:ℝ) ≤ C :=
    le_trans (Nat.cast_le.mpr card_image_le) (le_of_eq m.2)
  calc
    _ ≤ ∑ i, ((if i ∈ S then (1:ℝ) else 0) + x.val i/(1-ε)) := by
      apply sum_le_sum
      intro i _
      have pos := div_nonneg (x.property.1 i) p.le
      by_cases hS : i ∈ S
      · by_cases hw : win i <;> simp [hw,hS] <;> linarith
      · by_cases hw : win i
        · simpa only [if_pos hw,if_neg hS,zero_add] using (one_le_div p).mpr (B i hS hw)
        · simpa [hw,hS] using pos
    _ ≤ _ := by
      rw [sum_add_distrib, sum_boole, ← sum_div, x.property.2]
      have e : univ.filter (fun i => i ∈ S) = S := by ext; simp
      rw [e]
      exact add_le_add_left b _

theorem by_rows (W : Fin n → Set Ω) (C : Ω → ℝ)
    (hm : ∀ i, MeasurableSet (W i)) (hp : ∀ i, 2/3 ≤ μ.real (W i))
    (hC : Integrable C μ) (hQ : (∫ w, C w ∂μ) ≤ Q)
    (each : ∀ w, (∑ i, if w ∈ W i then (1:ℝ) else 0) ≤ C w + 1/(1-ε)) :
    2*(n:ℝ)/3 - 1/(1-ε) ≤ Q := by
  let f (i : Fin n) := (W i).indicator (fun _ => (1:ℝ))
  have hi (i) (_ : i ∈ univ) : Integrable (f i) μ :=
    (integrable_const _).indicator (hm i)
  have u : (∫ w, ∑ i, f i w ∂μ) ≤ ∫ w, (C w + 1/(1-ε)) ∂μ :=
    integral_mono (integrable_finsetSum _ hi) (hC.add (integrable_const _))
      (fun w => by simpa only [f,Set.indicator] using each w)
  rw [integral_finsetSum _ hi,integral_add hC (integrable_const _),integral_const] at u
  have v : (∑ _i : Fin n, (2:ℝ)/3) ≤ ∑ i, ∫ w, f i w ∂μ :=
    sum_le_sum fun i _ => (hp i).trans_eq (integral_indicator_one (hm i)).symm
  have low := v.trans u
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,probReal_univ,one_smul] at low
  linarith

#print axioms on_tape
#print axioms by_rows
end RowSearch
end
end Complexity
