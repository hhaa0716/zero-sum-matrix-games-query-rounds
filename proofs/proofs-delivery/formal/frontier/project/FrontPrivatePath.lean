import FrontStageRandom

/-! Absolute indexing of a finite private tape. Finite branching makes any
    predicate of a finite family of states measurable, even on a shared tape. -/
namespace Paper01.FrontPrivatePath

open Finset MeasureTheory Upper
open scoped Classical
noncomputable section

variable {X Z : Type*} {S : ℕ → Type*}

def tapeAt [Inhabited Z] {T : ℕ} (z : Fin T → Z) (t : ℕ) : Z :=
  if h : t < T then z ⟨t,h⟩ else default

def forward (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (x₀ : X) (u : ℕ → Z) : ℕ → X
  | 0 => x₀
  | t+1 => let x := forward sample step x₀ u t
           step t x (sample t x (u t))

theorem run_segment [MeasurableSpace Z] (sample : (t : ℕ) → X → Z → S t)
    (step : (t : ℕ) → X → S t → X) (x₀ : X) (u : ℕ → Z) (k j : ℕ) :
    VaryingSeed.run sample step k j (forward sample step x₀ u j)
      (fun i => u (j+i.val)) = forward sample step x₀ u (j+k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    change VaryingSeed.run sample step k (j+1) (forward sample step x₀ u (j+1))
        (fun i => u (j+(i.val+1))) = forward sample step x₀ u (j+(k+1))
    rw [show j+(k+1) = (j+1)+k by omega]
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih (j+1)

theorem run_eq_forward [MeasurableSpace Z] [Inhabited Z]
    (sample : (t : ℕ) → X → Z → S t)
    (step : (t : ℕ) → X → S t → X) (x₀ : X) {T : ℕ} (z : Fin T → Z) :
    VaryingSeed.run sample step T 0 x₀ z = forward sample step x₀ (tapeAt z) T := by
  simpa [forward, tapeAt] using run_segment sample step x₀ (tapeAt z) T 0

private def reach [∀ t, Fintype (S t)] (step : (t : ℕ) → X → S t → X)
    (x₀ : X) : ℕ → Finset X
  | 0 => {x₀}
  | t+1 => (reach step x₀ t).biUnion (fun x => univ.image (step t x))

private theorem mem_reach [∀ t, Fintype (S t)] (sample : (t : ℕ) → X → Z → S t)
    (step : (t : ℕ) → X → S t → X) (x₀ : X) (u : ℕ → Z) (t : ℕ) :
    forward sample step x₀ u t ∈ reach step x₀ t := by
  induction t with
  | zero => simp [reach,forward]
  | succ t ih =>
    exact mem_biUnion.mpr ⟨_,ih,mem_image_of_mem _ (mem_univ _)⟩

theorem finite_range [∀ t, Fintype (S t)] [Inhabited Z] (sample : (t : ℕ) → X → Z → S t)
    (step : (t : ℕ) → X → S t → X) (x₀ : X) (T t : ℕ) :
    (Set.range (fun z : Fin T → Z => forward sample step x₀ (tapeAt z) t)).Finite := by
  apply (reach step x₀ t).finite_toSet.subset
  rintro _ ⟨z,rfl⟩
  exact mem_reach _ _ _ _ _

theorem tapeAt_measurable [Inhabited Z] [MeasurableSpace Z] (T t : ℕ) :
    Measurable (fun z : Fin T → Z => tapeAt z t) := by
  by_cases h : t<T
  · simpa [tapeAt,h] using (measurable_pi_apply (⟨t,h⟩ : Fin T) :
      Measurable (fun z : Fin T → Z => z ⟨t,h⟩))
  · simp [tapeAt,h,measurable_const]

/-- The law of a fixed-input absolute-tape path coincides with the adaptive
    finite tree even when the node distributions depend on previous answers. -/
theorem event_law [∀ t, Fintype (S t)] [Inhabited Z] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (weight : (t : ℕ) → X → S t → ℝ)
    (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (event : X → Prop) (fib : ∀ t x a, MeasurableSet {u | sample t x u = a})
    (atom : ∀ t x a, μ.real {u | sample t x u = a} = weight t x a)
    (x₀ : X) (T : ℕ) :
    MeasurableSet {z : Fin T → Z | event (forward sample step x₀ (tapeAt z) T)} ∧
      (Measure.pi (fun _ : Fin T => μ)).real {z | event (forward sample step x₀ (tapeAt z) T)} =
         VaryingTree.probability weight step event T 0 x₀ := by
  simpa only [run_eq_forward] using
    VaryingSeed.event_law μ weight sample step event fib atom T 0 x₀

theorem success [∀ t, Fintype (S t)] [Inhabited Z] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (weight : (t : ℕ) → X → S t → ℝ)
    (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (fib : ∀ t x a, MeasurableSet {u | sample t x u = a})
    (atom : ∀ t x a, μ.real {u | sample t x u = a} = weight t x a)
    (nonneg : ∀ t x a, 0 ≤ weight t x a) (total : ∀ t x, ∑ a, weight t x a = 1)
    (good : ℕ → X → Prop) (win : X → Prop) (T : ℕ) (ε : ℕ → ℝ)
    (he : ∀ t<T, 0≤ε t) (localBound : ∀ t<T, ∀ x, good t x →
      ∑ a ∈ univ.filter (fun a => ¬good (t+1) (step t x a)), weight t x a ≤ ε t)
    (fin : ∀ x, good T x → win x) (x₀ : X) (start : good 0 x₀) :
    1-∑ t ∈ range T, ε t ≤
      (Measure.pi (fun _ : Fin T => μ)).real {z | win (forward sample step x₀ (tapeAt z) T)} := by
  let W := {z : Fin T → Z | win (forward sample step x₀ (tapeAt z) T)}
  have h := event_law μ weight sample step (fun x => ¬win x) fib atom x₀ T
  have hb := VaryingTree.first_failure weight step nonneg total good (fun x => ¬win x)
    T ε he localBound (fun x hx => not_not_intro (fin x hx)) x₀ start
  have b : (Measure.pi (fun _ : Fin T => μ)).real Wᶜ ≤ ∑ t ∈ range T, ε t := h.2.le.trans hb
  have m : MeasurableSet Wᶜ := h.1
  change _ ≤ (Measure.pi (fun _ : Fin T => μ)).real W
  have c := measureReal_compl (μ := Measure.pi (fun _ : Fin T => μ)) m
  rw [compl_compl, probReal_univ] at c
  linarith

/-- Measurability for every read prefix, without imposing a measurable
    structure on states, policies, or their noncomputably selected readout. -/
theorem event_measurable [∀ t, Fintype (S t)] [Inhabited Z] [MeasurableSpace Z]
    (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (fib : ∀ t x a, MeasurableSet {u | sample t x u = a}) (x₀ : X) (T t : ℕ)
    (P : X → Prop) :
    MeasurableSet {z : Fin T → Z | P (forward sample step x₀ (tapeAt z) t)} := by
  classical
  induction t generalizing P with
  | zero =>
    by_cases h : P x₀ <;> simp [forward,h]
  | succ t ih =>
    let v := fun z : Fin T → Z => forward sample step x₀ (tapeAt z) t
    let Q : (reach step x₀ t) → S t → Set (Fin T → Z) := fun x a =>
      if P (step t x a) then {z | v z = x} ∩ {z | sample t x (tapeAt z t) = a} else ∅
    have ident : {z : Fin T → Z | P (forward sample step x₀ (tapeAt z) (t+1))} =
        ⋃ x, ⋃ a, Q x a := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨⟨v z,mem_reach _ _ _ _ _⟩,sample t (v z) (tapeAt z t),
          by simpa [Q,h,forward,v] using h⟩
      · rintro ⟨x,a,h⟩
        by_cases hp : P (step t x a)
        · have mm : v z = x ∧ sample t x (tapeAt z t)=a := by simpa [Q,hp] using h
          change P (step t (v z) (sample t (v z) (tapeAt z t)))
          rwa [mm.1,mm.2]
        · simp [Q,hp] at h
    rw [ident]
    apply MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun a => ?_
    by_cases h : P (step t x a)
    · simp only [Q, if_pos h]
      exact (ih (fun y => y=x)).inter ((fib t x a).preimage (tapeAt_measurable T t))
    · simp [Q,h]

/-- Any deterministic readout of finitely many finite-range observations
    has measurable events once the fibers of every component are measurable.
    Components may be thresholds, dates, or entire visible records. -/
theorem joint_measurable {Ω I : Type*} {Y : I → Type*} [MeasurableSpace Ω] [Fintype I]
    (f : (i : I) → Ω → Y i) (finite : ∀ i, (Set.range (f i)).Finite)
    (fiber : ∀ i y, MeasurableSet {z | f i z = y}) (P : ((i : I) → Y i) → Prop) :
    MeasurableSet {z | P (fun i => f i z)} := by
  classical
  let (i : I) : Fintype (Set.range (f i)) := (finite i).fintype
  let Representatives := (i : I) → Set.range (f i)
  let Valid := {r : Representatives // P (fun i => (r i).1)}
  have eq : {z | P (fun i => f i z)} =
      ⋃ r : Valid, ⋂ i, {z | f i z = (r.val i).val} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · intro h
      exact ⟨⟨fun i => ⟨f i z,⟨z,rfl⟩⟩,h⟩,fun _ => rfl⟩
    · rintro ⟨r,h⟩
      rw [funext h]
      exact r.property
  rw [eq]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iInter fun i => fiber i (r.val i).val

/-- A deterministic readout of a finite observation, including any valuation
    at a fixed matrix, has measurable preimages of arbitrary predicates. -/
theorem readout_measurable {Ω Y : Type*} [MeasurableSpace Ω]
    (q : Ω → Y) (fin : (Set.range q).Finite)
    (fiber : ∀ y, MeasurableSet {z | q z = y}) (P : Y → Prop) :
    MeasurableSet {z | P (q z)} := by
  simpa only using joint_measurable (I := Unit) (Y := fun _ => Y)
    (fun _ => q) (fun _ => fin) (fun _ => fiber) (fun r => P (r ()))

/-- One stage's observation contains its pre-query state and its complete
    finite atom. It need not be reconstructible from the next state. -/
def observation [Inhabited Z] (sample : (t : ℕ) → X → Z → S t)
    (step : (t : ℕ) → X → S t → X) (x₀ : X) (T t : ℕ) (z : Fin T → Z) : X × S t :=
  let x := forward sample step x₀ (tapeAt z) t
  (x, sample t x (tapeAt z t))

theorem observation_finite [∀ t, Fintype (S t)] [Inhabited Z]
    (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (x₀ : X) (T t : ℕ) : (Set.range (observation sample step x₀ T t)).Finite := by
  apply ((finite_range sample step x₀ T t).prod (Set.finite_univ (α := S t))).subset
  rintro _ ⟨z,rfl⟩
  exact ⟨⟨z,rfl⟩,Set.mem_univ _⟩

theorem observation_fiber [∀ t, Fintype (S t)] [Inhabited Z] [MeasurableSpace Z]
    (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (fib : ∀ t x a, MeasurableSet {u | sample t x u = a}) (x₀ : X) (T t : ℕ)
    (y : X × S t) : MeasurableSet {z | observation sample step x₀ T t z = y} := by
  rcases y with ⟨x,a⟩
  have eq : {z | observation sample step x₀ T t z = (x,a)} =
      {z | forward sample step x₀ (tapeAt z) t = x} ∩
      {z | sample t x (tapeAt z t) = a} := by
    ext z
    simp only [observation, Prod.mk.injEq, Set.mem_ofPred_eq,Set.mem_inter_iff]
    constructor <;> rintro ⟨e,h⟩
    · exact ⟨e,by rwa [←e]⟩
    · exact ⟨e,by rwa [e]⟩
  rw [eq]
  exact (event_measurable sample step fib x₀ T t (·=x)).inter
    ((fib t x a).preimage (tapeAt_measurable T t))

/-- A union bound on the one tape shared by all thresholds. -/
theorem union_success {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (win : I → Set Ω) (ε : I → ℝ)
    (hm : ∀ i, MeasurableSet (win i)) (hs : ∀ i, 1-ε i ≤ μ.real (win i)) :
    MeasurableSet (⋂ i, win i) ∧ 1-∑ i, ε i ≤ μ.real (⋂ i, win i) := by
  have bound : μ.real (⋃ i, (win i)ᶜ) ≤ ∑ i, ε i := by
    apply (measureReal_iUnion_fintype_le _).trans
    apply sum_le_sum
    intro i _
    rw [measureReal_compl (hm i),probReal_univ]
    linarith [hs i]
  refine ⟨MeasurableSet.iInter hm,?_⟩
  have eq : (⋂ i, win i) = (⋃ i, (win i)ᶜ)ᶜ := by simp
  rw [eq,measureReal_compl (MeasurableSet.iUnion fun i => (hm i).compl),probReal_univ]
  linarith

end
end Paper01.FrontPrivatePath
