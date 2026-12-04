import TightMWBasic
import FrontPrivatePath

/-! Adaptive finite sampling on a fixed private tape. If each proposal kernel
dominates a fraction of the ideal multiplicative-weights kernel on every
history of the appropriate length, terminal event probabilities differ on
the lower side by at most the sum of the per-step deficits. -/
namespace Paper01.TightTape

noncomputable section
open MeasureTheory Finset Upper
open scoped Classical

variable {Y Z : Type*} [Fintype Y] [MeasurableSpace Z]

private theorem atom_total (P : Measure Z) [IsProbabilityMeasure P]
    (f : Z → Y) (hm : ∀ v, MeasurableSet {z | f z = v}) :
    ∑ v, P.real {z | f z = v} = 1 := by
  have dis : Pairwise (fun i j => Disjoint {z | f z = i} {z | f z = j}) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  have all : (⋃ v, {z | f z = v}) = Set.univ := by ext z; simp
  rw [← measureReal_iUnion_fintype dis hm, all, probReal_univ]

private abbrev appendAction (_t : ℕ) (h : List Y) (v : Y) := v :: h

private theorem comparison (p q : ℕ → List Y → Y → ℝ)
    (pn : ∀ t h v, 0 ≤ p t h v) (pt : ∀ t h, ∑ v, p t h v = 1)
    (qn : ∀ t h v, 0 ≤ q t h v) (qt : ∀ t h, ∑ v, q t h v = 1)
    (good : List Y → Prop) (T : ℕ) {e : ℝ} (he : 0 ≤ e)
    (dom : ∀ t < T, ∀ h : List Y, h.length = t → ∀ v, (1-e)*p t h v ≤ q t h v)
    (k t : ℕ) (h : List Y) (ht : t+k ≤ T) (hh : h.length = t) :
    VaryingTree.probability p appendAction good k t h - k*e ≤
      VaryingTree.probability q appendAction good k t h := by
  induction k generalizing t h with
  | zero => simp [VaryingTree.probability]
  | succ k ih =>
    let F (v : Y) := VaryingTree.probability p appendAction good k (t+1) (v::h)
    let G (v : Y) := VaryingTree.probability q appendAction good k (t+1) (v::h)
    let m := ∑ v, p t h v * F v
    have fn (v : Y) : 0 ≤ F v :=
      (VaryingTree.in_unit p appendAction pn pt good k (t+1) (v::h)).1
    have m1 : m ≤ 1 :=
      (VaryingTree.in_unit p appendAction pn pt good (k+1) t h).2
    have hd : (1-e)*m ≤ ∑ v, q t h v * F v := by
      unfold m
      rw [mul_sum]
      apply sum_le_sum
      intro v _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (dom t (by omega) h hh v) (fn v)
    have hnext : ∑ v, q t h v * (F v - k*e) ≤ ∑ v, q t h v * G v := by
      apply sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left
        (ih (t+1) (v::h) (by omega) (by simp [hh])) (qn t h v)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, qt, one_mul] at hnext
    change m - (k+1 : ℕ)*e ≤ ∑ v, q t h v * G v
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg he (sub_nonneg.mpr m1)]

open TightMW

private def pairWeight {n : ℕ} (A : Board n) (η : ℝ)
    (_t : ℕ) (h : Hist n) (v : Fin n × Fin n) :=
  rowP A η h v.1 * colP A η h v.2

private theorem pair_weighted_sum {n : ℕ} (A : Board n) (η : ℝ)
    (t : ℕ) (h : Hist n) (f : Fin n × Fin n → ℝ) :
    ∑ v, pairWeight A η t h v * f v =
      ∑ i, rowP A η h i * ∑ j, colP A η h j * f (i,j) := by
  simp only [Fintype.sum_prod_type, pairWeight, mul_sum, mul_assoc]

private theorem ideal_probability {n : ℕ} (A : Board n) (η : ℝ)
    (good : Hist n → Prop) (k t : ℕ) (h : Hist n) :
    VaryingTree.probability (pairWeight A η) appendAction good k t h =
      ev A η k h (fun h' => if good h' then 1 else 0) := by
  induction k generalizing t h with
  | zero => rfl
  | succ k ih =>
    simp only [VaryingTree.probability, ih, pair_weighted_sum, ev, step, appendAction]

/-- Transfer any ideal terminal event to a deterministic replay of fresh
independent private seeds. Only conditional bounds at reachable lengths
are required. No measurable structure is needed on distributions or policies. -/
theorem event_bound {n : ℕ} [NeZero n] (P : Measure Z) [IsProbabilityMeasure P]
    (A : Board n) {η e : ℝ} (hη : 0 ≤ η) (he : 0 ≤ e) (T : ℕ)
    (sample : ℕ → Hist n → Z → Fin n × Fin n) (good : Hist n → Prop)
    (hm : ∀ t h v, MeasurableSet {z | sample t h z = v})
    (hdom : ∀ t < T, ∀ h : Hist n, h.length = t → ∀ v,
      (1-e)*(rowP A η h v.1 * colP A η h v.2) ≤ P.real {z | sample t h z = v}) :
    MeasurableSet {z | good (VaryingSeed.run sample (fun _ h v => v::h) T 0 [] z)} ∧
      ev A η T [] (fun h => if good h then 1 else 0) - T*e ≤
        (Measure.pi (fun _ : Fin T => P)).real
          {z | good (VaryingSeed.run sample (fun _ h v => v::h) T 0 [] z)} := by
  let q (t : ℕ) (h : Hist n) (v : Fin n × Fin n) := P.real {z | sample t h z = v}
  have law := VaryingSeed.event_law P q sample appendAction good hm (fun _ _ _ => rfl) T 0 []
  refine ⟨law.1, ?_⟩
  rw [law.2, ← ideal_probability A η good T 0 []]
  apply comparison _ q _ _ _ _ good T he hdom T 0 [] (by omega) rfl
  · exact fun _ h v => mul_nonneg (rowP_pos A hη h v.1).le (colP_pos A hη h v.2).le
  · intro t h
    simpa [pairWeight, colP_sum A hη, rowP_sum A hη] using
      pair_weighted_sum A η t h (fun _ => 1)
  · exact fun _ _ _ => ENNReal.toReal_nonneg
  · exact fun t h => atom_total P (sample t h) (hm t h)

#print axioms event_bound
end
end Paper01.TightTape
