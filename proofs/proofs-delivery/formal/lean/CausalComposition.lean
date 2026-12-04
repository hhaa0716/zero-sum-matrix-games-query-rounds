import CausalCompiler

/-! Composition of fixed-length adaptive stages. The table is used to
describe ideal trajectories and is eliminated by `compiled_rounds`. Stage
lengths may vary with the public iteration number. Stage inputs can depend
on all answers to earlier queries. -/
namespace Paper01.Upper.CausalCompiler

variable {Cell Entry X Y : Type}
abbrev Plans (Cell Entry : Type) := Board Cell Entry → ℕ → List Cell

def appendPlan (first : Plans Cell Entry) (T : ℕ) (middle : Board Cell Entry → X)
    (next : X → Plans Cell Entry) : Plans Cell Entry :=
  fun A j => if j < T then first A j else next (middle A) A (j-T)

theorem append_causal {ok : Board Cell Entry → Prop}
    {P : Plans Cell Entry} {f : Board Cell Entry → X} {T S : ℕ}
    {Q : X → Plans Cell Entry} {g : X → Board Cell Entry → Y}
    (hp : Causal ok P f T) (hq : ∀ x, Causal ok (Q x) (g x) S) :
    Causal ok (appendPlan P T f Q) (fun A => g (f A) A) (T+S) := by
  have left {A B} {t k : ℕ} (h : agree (appendPlan P T f Q) A B t)
      (hk : k ≤ t) (hl : k ≤ T) : agree P A B k := by
    intro j hj p hmem
    apply h j (by omega) p
    simpa [appendPlan, show j < T by omega] using hmem
  have right {A B} {t k : ℕ} (h : agree (appendPlan P T f Q) A B t)
      (hk : T+k ≤ t) : agree (Q (f A)) A B k := by
    intro j hj p hmem
    apply h (T+j) (by omega) p
    simpa [appendPlan] using hmem
  constructor
  · intro A B hA hB t ht h
    by_cases early : t < T
    · simpa [appendPlan, early] using hp.next A B hA hB t early (left h (le_refl _) early.le)
    · have same := hp.final A B hA hB (left h (by omega) (le_refl _))
      simp only [appendPlan, if_neg early, ← same]
      apply (hq (f A)).next A B hA hB _ (by omega)
      exact right h (by omega)
  · intro A B hA hB h
    have same := hp.final A B hA hB (left h (by omega) (le_refl _))
    rw [← same]
    exact (hq (f A)).final A B hA hB (right h (le_refl _))

def totalRounds (steps : ℕ → ℕ) (K : ℕ) := ∑ i ∈ Finset.range K, steps i

def stateAt (x : X) (step : ℕ → X → Board Cell Entry → X) (A : Board Cell Entry) : ℕ → X
  | 0 => x
  | k+1 => step k (stateAt x step A k) A

def composedPlan (x : X) (steps : ℕ → ℕ) (P : ℕ → X → Plans Cell Entry)
    (step : ℕ → X → Board Cell Entry → X) : ℕ → Plans Cell Entry
  | 0 => fun _ _ => []
  | k+1 => appendPlan (composedPlan x steps P step k) (totalRounds steps k)
      (fun A => stateAt x step A k) (P k)

theorem stages_causal (ok : Board Cell Entry → Prop) (x : X) (steps : ℕ → ℕ)
    (P : ℕ → X → Plans Cell Entry) (step : ℕ → X → Board Cell Entry → X)
    (H : ∀ i y, Causal ok (P i y) (step i y) (steps i)) (K : ℕ) :
    Causal ok (composedPlan x steps P step K) (fun A => stateAt x step A K) (totalRounds steps K) := by
  induction K with
  | zero =>
    constructor
    · intro A B hA hB t ht; simp [totalRounds] at ht
    · intro A B hA hB h; rfl
  | succ k ih =>
    simpa only [composedPlan, totalRounds, Finset.sum_range_succ, stateAt] using
      (append_causal ih (H k))

/-- The charged number of entries adds across stages along the actual
visited states, including rounds of length zero. -/
theorem append_cost (P : Plans Cell Entry) (T : ℕ) (f : Board Cell Entry → X)
    (Q : X → Plans Cell Entry) (S : ℕ) (A : Board Cell Entry) :
    (∑ j ∈ Finset.range (T+S), (appendPlan P T f Q A j).length) =
    (∑ j ∈ Finset.range T, (P A j).length) + ∑ j ∈ Finset.range S, (Q (f A) A j).length := by
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp [appendPlan, Finset.mem_range.mp hj]
  · apply Finset.sum_congr rfl
    intro j _
    simp [appendPlan]

theorem stages_cost (x : X) (steps : ℕ → ℕ) (P : ℕ → X → Plans Cell Entry)
    (step : ℕ → X → Board Cell Entry → X) (A : Board Cell Entry) (K : ℕ) :
    (∑ j ∈ Finset.range (totalRounds steps K), (composedPlan x steps P step K A j).length) =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range (steps i), (P i (stateAt x step A i) A j).length := by
  induction K with
  | zero => simp [totalRounds]
  | succ k ih =>
    rw [show totalRounds steps (k+1) = totalRounds steps k + steps k from Finset.sum_range_succ ..]
    rw [composedPlan, append_cost, ih, Finset.sum_range_succ]

#print axioms stages_causal
#print axioms stages_cost
end Paper01.Upper.CausalCompiler
