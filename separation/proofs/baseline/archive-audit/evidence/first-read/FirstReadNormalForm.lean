import CachedCompiler
import WholeModel

/-! Exact normalization for any history-only private-tape rule on a fixed board.
The raw transcript may name a cell more than once. The normalized rule returns
the same answer and its raw query count equals the number of distinct addresses
in the original run, separately on each input and each tape. -/

namespace Paper01.FirstReadNormalForm
open Paper01.Adaptive Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler

variable {Cell Entry Result : Type} [DecidableEq Cell]

def addresses : Transcript Cell Entry → Finset Cell
  | [] => ∅
  | batch :: history => addresses history ∪ (batch.map Prod.fst).toFinset

def planOf (ask : Rule Cell Entry) (A : Board Cell Entry) (t : ℕ) :=
  ask t (run ask (fun _ => A) t)

theorem seen_eq (ask : Rule Cell Entry) (A : Board Cell Entry) (t : ℕ) :
    seen (planOf ask) A t = addresses (run ask (fun _ => A) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [seen, run, addresses, planOf, ih, Function.comp_def]

omit [DecidableEq Cell] in
private theorem causalOf (ask : Rule Cell Entry) (decode : Transcript Cell Entry → Result)
    (T : ℕ) : Causal (fun _ => True) (planOf ask)
      (fun A => decode (run ask (fun _ => A) T)) T := by
  constructor
  · intro A B _ _ t _ h
    exact congrArg (ask t) (run_eq_on_simulated_queries ask (fun _ => A) (fun _ => B) t h)
  · intro A B _ _ h
    exact congrArg decode (run_eq_on_simulated_queries ask (fun _ => A) (fun _ => B) T h)

/-- The normalized algorithm is chosen before the input. No measurability
assumption is needed for the two pointwise equalities, which transfer every
given success event and expected cost. -/
theorem normalize {Tape : Type*} (ask : Tape → Rule Cell Entry)
    (decode : Tape → Transcript Cell Entry → Result) (T : ℕ) :
    ∃ (pay : Tape → Rule Cell Entry) (read : Tape → Transcript Cell Entry → Result),
      ∀ t A, let raw := run (ask t) (fun _ => A) T
             let paid := run (pay t) (fun _ => A) T
             read t paid = decode t raw ∧ queryCount paid = (addresses raw).card := by
  classical
  let ok : Board Cell Entry → Prop := fun _ => True
  let plan := fun t => cached (planOf (ask t))
  let ans := fun t A => decode t (run (ask t) (fun _ => A) T)
  have hcaus (t : Tape) : Causal ok (plan t) (ans t) T :=
    cached_causal (causalOf (ask t) (decode t) T)
  refine ⟨fun t => queryRule ok (plan t), fun t => readOutput (decode t []) ok (plan t) (ans t) T, ?_⟩
  intro t A
  constructor
  · exact compiled_output (hcaus t) A trivial (decode t [])
  · rw [compiled_cost (hcaus t) A trivial]
    exact (cached_count (planOf (ask t)) A T).trans (congrArg Finset.card (seen_eq (ask t) A T))

#print axioms normalize

open MeasureTheory Paper01.PathCollision Paper01.ValueQueryModel
open BinaryReduction.WholeWindow

theorem expected_count_and_success {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ask : Ω → Rule Cell Entry) (out : Ω → Transcript Cell Entry → Result) (T : ℕ) :
    ∃ (pay : Ω → Rule Cell Entry) (read : Ω → Transcript Cell Entry → Result),
      ∀ (A : Board Cell Entry) (wins : Result → Prop),
      (∫ w, (queryCount (run (pay w) (fun _ => A) T) : ℝ) ∂μ) =
        ∫ w, ((addresses (run (ask w) (fun _ => A) T)).card : ℝ) ∂μ ∧
      {w | wins (read w (run (pay w) (fun _ => A) T))} =
        {w | wins (out w (run (ask w) (fun _ => A) T))} := by
  obtain ⟨pay, read, h⟩ := normalize ask out T
  refine ⟨pay, read, ?_⟩
  intro A wins
  constructor
  · simp only [fun w => (h w A).2]
  · ext w
    change wins (read w (run (pay w) (fun _ => A) T)) ↔ wins (out w (run (ask w) (fun _ => A) T))
    rw [(h w A).1]

#print axioms expected_count_and_success

/-- Same success and measurability assumptions as the historical model. Only
the billing function is changed to the number of distinct physical cells. -/
def FirstReadAlgorithm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} [NeZero n]
    (D : InputClass) (task : Task) (s : ℝ) (T : ℕ) (q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Paper01.PathCollision.Cell n) ℚ)
    (out : Ω → Transcript (Paper01.PathCollision.Cell n) ℚ → Output task n),
    ∀ A : MatrixInput n, Allowed D A →
      let cost := fun w => (addresses (observe ask T A w)).card
      let wins := {w | Good A s task (out w (observe ask T A w))}
      Measurable cost ∧ Integrable (fun w => (cost w : ℝ)) μ ∧
      (∫ w, (cost w : ℝ) ∂μ) ≤ q ∧ MeasurableSet wins ∧ (2/3:ℝ) ≤ μ.real wins

/-- Thus every historical impossibility theorem for HasAlgorithm also
excludes an arbitrary replay-and-cache strategy paying for distinct cells. -/
theorem firstRead_to_original {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} [NeZero n] {D : InputClass} {task : Task} {s : ℝ} {T : ℕ} {q : ℝ}
    (h : FirstReadAlgorithm (n:=n) μ D task s T q) :
    HasAlgorithm (n:=n) μ D task s T q := by
  obtain ⟨ask, out, performance⟩ := h
  obtain ⟨pay, read, same⟩ := normalize ask out T
  refine ⟨pay, read, ?_⟩
  intro A allowed
  obtain ⟨hm, hi, hc, hw, hp⟩ := performance A allowed
  have cc (w : Ω) : queryCount (observe pay T A w) = (addresses (observe ask T A w)).card :=
    (same w (fun p => A p.1 p.2)).2
  have oo (w : Ω) : read w (observe pay T A w) = out w (observe ask T A w) :=
    (same w (fun p => A p.1 p.2)).1
  exact ⟨by simpa only [cc] using hm, by simpa only [cc] using hi,
         by simpa only [cc] using hc, by simpa only [oo] using hw,
         by simpa only [oo] using hp⟩

#print axioms firstRead_to_original
end Paper01.FirstReadNormalForm
