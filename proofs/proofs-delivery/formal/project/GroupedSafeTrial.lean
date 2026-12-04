import GroupedTrial
import GroupedCutoff
import GroupedRowDraw

/-! Only H count groups are surveyed in each physical round. Feasibility
on exactly the rows read from those groups suffices for the trial's final
candidate. The survey event is evaluated before the candidate is chosen. -/

namespace Paper01.Upper.GroupedSafeTrial

open Finset DenseRun DenseStage GroupedTrial GroupMarks Paper01.DensePotential
open scoped Classical BigOperators
noncomputable section

variable {n N k : ℕ}

def FiniteCover (A : Matrix n) (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n))
    (T : ℕ) (v δ a : ℝ) (L : ℕ) : Prop :=
  let M := marks (data A tape draws T v δ L) v δ
  ∀ t < T, (∀ i, tally M t i < ⌈1/a⌉₊+1) → ∀ h : Fin (⌈1/a⌉₊+1),
    GroupedRowDraw.Covers A (group M t h) (draws t h) v δ ((n:ℝ)^(-a)/(T:ℝ))

theorem safe_and_cover [NeZero n] {T : ℕ} {a : ℝ} (hn : 1 < n) (hT : 0<T) (ha : 0<a)
    (A : Matrix n) (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n))
    (v δ : ℝ) (hδ : 0 ≤ δ) (L m : ℕ)
    (last : (RestrictedSolve.feasible A (rows tape draws T T) v).Nonempty)
    (good : ∀ t < T, SampleGood A (rows tape draws T t) tape v δ L m t)
    (finite : FiniteCover A tape draws T v δ a L) :
    (∀ t ≤ T, ∀ i, tally (marks (data A tape draws T v δ L) v δ) t i < ⌈1/a⌉₊+1) ∧
      GroupCover A tape draws T v δ ((n:ℝ)^(-a)/(T:ℝ)) L := by
  let d := data A tape draws T v δ L
  let M := marks d v δ
  have opt (t : ℕ) (ht : t < T) := local_opt A (rows tape draws T t) tape v δ L t hδ
    (show (RestrictedSolve.feasible A (rows tape draws T t) v).Nonempty by
      obtain ⟨z, hz⟩ := last
      exact ⟨z,hz.1,fun i hi => hz.2 i (GroupedTrial.rows_mono tape draws T ht.le hi)⟩)
  have safe := (GroupedCutoff.finite_prefix_from_estimates (v := v) (δ := δ) hn hT ha M
    (fun t i => DTdot (d t).opt.columns (A i)) (fun t => (d t).est)
    (by
      intro t ht before h hh
      have prob := (opt t ht).1.1
      apply finite t ht before ⟨h,hh⟩ _ prob.1 prob.2
      exact fun i hi => (opt t ht).1.2 i (Or.inl ⟨t,le_rfl,ht,h,hi⟩))
    (by
      intro t ht i
      have est : |(d t).est i - DTdot (d t).opt.columns (A i)| ≤ δ := (good t ht).estimate i
      linarith [(abs_le.mp est).2])
    (fun _ _ _ hi => (mem_filter.mp hi).2)).1
  refine ⟨safe,?_⟩
  intro t ht h y hy hf
  apply GroupedCutoff.extend_coverage _ (safe t ht.le)
  exact fun hh => finite t ht (safe t ht.le) ⟨h,hh⟩ y hy.1 hy.2 hf

theorem actual_output_finite [NeZero n] (hn : 1 < n) (A : Matrix n)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n)) (T : ℕ) (hT : 0<T)
    (v δ a : ℝ) (hδ : 0<δ) (ha : 0<a)
    (last : (RestrictedSolve.feasible A (rows tape draws T T) v).Nonempty)
    (good : ∀ t < T, SampleGood A (rows tape draws T t) tape v δ
      (potentialDepth n) (clippingExponent n a) t)
    (finite : FiniteCover A tape draws T v δ a (potentialDepth n)) :
    let y := column A tape draws T v δ (potentialDepth n)
    Prob y ∧ ∀ i, DTdot y (A i) ≤ v + 5*δ + ((⌈1/a⌉₊+1:ℕ):ℝ)*((8/a)+3*T*δ)/(T:ℝ)^2 :=
  actual_output hn A hA tape draws T hT v δ a hδ ha last good
    (safe_and_cover hn hT ha A tape draws v δ hδ.le _ _ last good finite).2

#print axioms actual_output_finite
end
end Paper01.Upper.GroupedSafeTrial
