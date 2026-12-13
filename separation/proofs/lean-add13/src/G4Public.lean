import G4Real

/-! Measurability on every discrete action path. The parameters below
    include the Euclidean space of past rewards with coordinate projections.
    Observations are allowed to be arbitrary measurable functions of them. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver BinaryReduction.WholeWindow
open Real Filter
open scoped Classical
noncomputable section
variable {n b : ℕ} [NeZero n] {s ρ : ℝ}

inductive Hist {X : Type} [MeasurableSpace X] : (X → Past n) → Prop
  | nil : Hist (fun _ => [])
  | cons (c : Cell n) {h : X → Past n} {f : X → ℝ}
      (hh : Hist h) (hf : Measurable f) : Hist (fun x => (c,f x)::h x)

def Public (alg : Strategy n) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] {h : X → Past n}, Hist h → ∀ i,
    Measurable (fun x => (alg (h x)).1.val i) ∧ Measurable (fun x => (alg (h x)).2.val i)

omit [NeZero n] in
theorem decode_paths (hn : 2 ≤ n) {X : Type} [MeasurableSpace X] {h : X → Past n}
    (hh : Hist h) : (∃ a, ∀ x, decode hn (h x) = (none,a)) ∨
    (∃ c a, ∃ f : X → ℝ, Measurable f ∧ ∀ x, decode hn (h x) = (some (c,f x),a)) := by
  induction hh with
  | nil => exact Or.inl ⟨[],fun _ => rfl⟩
  | @cons c h f _ hf ih =>
    rcases ih with ⟨a,ha⟩ | ⟨d,a,_,_,ha⟩
    · right
      refine ⟨c,a,f,hf,fun x => ?_⟩
      rw [decode,ha]
    left
    refine ⟨(d,if c.1 = headRow hn then 1 else -1)::a,fun x => ?_⟩
    rw [decode,ha]

omit [NeZero n] in
theorem public_expansion (hn : 2 ≤ n) (alg : Strategy n) : Public (expandedAlg hn alg) := by
  intro X mx h hh i
  rcases decode_paths hn hh with ⟨a,ha⟩ | ⟨c,a,f,hf,ha⟩
  · simp only [expandedAlg,ha]
    exact ⟨measurable_const,measurable_const⟩
  simp only [expandedAlg,ha]
  have hs : MeasurableSet {x | |f x| ≤ 1} := measurableSet_le hf.abs measurable_const
  have e (x : X) : (publicCoin hn (f x)).1.val i =
      if |f x| ≤ 1 then
        (if i=headRow hn then (1+f x)/2 else 0) +
        (if i=tailRow hn then (1-f x)/2 else 0)
      else if i=headRow hn then 1 else 0 := by
    by_cases h : |f x| ≤ 1 <;> simp [publicCoin,h]
  have e' (x : X) : (publicCoin hn (f x)).2.val i =
      if i=headRow hn then 1 else 0 := by
    by_cases h : |f x| ≤ 1 <;> simp [publicCoin,h]
  simp only [e,e']
  refine ⟨Measurable.ite hs ?_ measurable_const,measurable_const⟩
  apply Measurable.add
  · by_cases a : i=headRow hn <;> simp only [a,↓reduceIte] <;> fun_prop
  · by_cases b : i=tailRow hn <;> simp only [b,↓reduceIte] <;> fun_prop

#print axioms public_expansion
end
end Review.Manuscript.Observed
