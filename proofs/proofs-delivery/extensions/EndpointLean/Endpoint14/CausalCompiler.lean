import AdaptiveTranscript

/-! Converting offline descriptions of adaptive queries into §8 history-only
rules. An offline description is usable only after agreement under all
alternative promised inputs has been proved. No unknown table is passed to
the compiled query rule or to its output map. -/
namespace Paper01.Upper.CausalCompiler
open Paper01.Adaptive

variable {Cell Entry Result : Type}
abbrev Board (Cell Entry : Type) := Cell → Entry

def rounds (plan : Board Cell Entry → ℕ → List Cell) (A : Board Cell Entry) :
    ℕ → Transcript Cell Entry
  | 0 => []
  | t+1 => (plan A t).map (fun p => (p, A p)) :: rounds plan A t

def agree (plan : Board Cell Entry → ℕ → List Cell) (A B : Board Cell Entry) (t : ℕ) : Prop :=
  ∀ j < t, ∀ p ∈ plan A j, A p = B p

theorem agreement_of_same_record {plan : Board Cell Entry → ℕ → List Cell}
    {A B : Board Cell Entry} {t : ℕ} (h : rounds plan A t = rounds plan B t) : agree plan A B t := by
  induction t with
  | zero => intro j hj; omega
  | succ t ih =>
    obtain ⟨last, hist⟩ := List.cons.inj h
    intro j hj p hp
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hprev | heq
    · exact ih hist j hprev p hp
    · subst j
      have pairOnB : (p, A p) ∈ (plan B t).map (fun q => (q, B q)) := by
        rw [← last]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨q, _, eq⟩ := List.mem_map.mp pairOnB
      obtain ⟨rfl, eq'⟩ := Prod.mk.inj eq
      exact eq'.symm

structure Causal (ok : Board Cell Entry → Prop) (plan : Board Cell Entry → ℕ → List Cell)
    (answer : Board Cell Entry → Result) (T : ℕ) : Prop where
  next : ∀ A B, ok A → ok B → ∀ t < T, agree plan A B t → plan A t = plan B t
  final : ∀ A B, ok A → ok B → agree plan A B T → answer A = answer B

private def Compatible (ok : Board Cell Entry → Prop) (plan : Board Cell Entry → ℕ → List Cell)
    (t : ℕ) (h : Transcript Cell Entry) (A : Board Cell Entry) : Prop :=
  ok A ∧ rounds plan A t = h

noncomputable def queryRule (ok : Board Cell Entry → Prop)
    (plan : Board Cell Entry → ℕ → List Cell) : Rule Cell Entry := by
  classical
  exact fun t h => if e : ∃ A, Compatible ok plan t h A then plan e.choose t else []

noncomputable def readOutput (fallback : Result) (ok : Board Cell Entry → Prop)
    (plan : Board Cell Entry → ℕ → List Cell) (answer : Board Cell Entry → Result)
    (T : ℕ) (h : Transcript Cell Entry) := by
  classical
  exact if e : ∃ A, Compatible ok plan T h A then answer e.choose else fallback

theorem compiled_rounds {ok : Board Cell Entry → Prop} {plan : Board Cell Entry → ℕ → List Cell}
    {answer : Board Cell Entry → Result} {T : ℕ} (causal : Causal ok plan answer T)
    (A : Board Cell Entry) (hA : ok A) {t : ℕ} (ht : t ≤ T) :
    run (queryRule ok plan) (fun _ => A) t = rounds plan A t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (by omega : t ≤ T)
    have e : ∃ B, Compatible ok plan t (rounds plan A t) B := ⟨A,hA,rfl⟩
    have hnext := causal.next e.choose A e.choose_spec.1 hA t (by omega)
      (agreement_of_same_record e.choose_spec.2)
    simp only [run, rounds, prev, queryRule, dif_pos e]
    rw [hnext]

theorem compiled_output {ok : Board Cell Entry → Prop} {plan : Board Cell Entry → ℕ → List Cell}
    {answer : Board Cell Entry → Result} {T : ℕ} (causal : Causal ok plan answer T)
    (A : Board Cell Entry) (hA : ok A) (fallback : Result) :
    readOutput fallback ok plan answer T (run (queryRule ok plan) (fun _ => A) T) = answer A := by
  classical
  rw [compiled_rounds causal A hA (le_refl T)]
  have e : ∃ B, Compatible ok plan T (rounds plan A T) B := ⟨A,hA,rfl⟩
  simp only [readOutput, dif_pos e]
  exact causal.final e.choose A e.choose_spec.1 hA (agreement_of_same_record e.choose_spec.2)

theorem compiled_cost {ok : Board Cell Entry → Prop} {plan : Board Cell Entry → ℕ → List Cell}
    {answer : Board Cell Entry → Result} {T : ℕ} (causal : Causal ok plan answer T)
    (A : Board Cell Entry) (hA : ok A) :
    queryCount (run (queryRule ok plan) (fun _ => A) T) =
      ∑ t ∈ Finset.range T, (plan A t).length := by
  rw [compiled_rounds causal A hA (le_refl T)]
  suffices ∀ t, queryCount (rounds plan A t) = ∑ u ∈ Finset.range t, (plan A u).length from this T
  intro t
  induction t with
  | zero => simp [rounds, queryCount]
  | succ t ih => simp [rounds, queryCount, ih, Finset.sum_range_succ, Nat.add_comm]

#print axioms compiled_output
#print axioms compiled_cost
end Paper01.Upper.CausalCompiler
