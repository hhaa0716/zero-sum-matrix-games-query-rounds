import CachedCompiler

/-! A finite-set schedule whose choice of each batch and final answer is
certified causal compiles to a single transcript rule. The rule works on
all boards at once. A pathwise hard budget is imposed *before* paying for
a batch, preserving the output whenever the union of the ideal batches fits. -/
namespace BinaryReduction.CrossOracleCompiler

open Finset Paper01.Adaptive
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler

variable {Cell Entry Result : Type} [DecidableEq Cell]

noncomputable def plan (cells : (Cell → Entry) → ℕ → Finset Cell) (A : Cell → Entry)
    (t : ℕ) : List Cell := (cells A t).toList

theorem seen_plan (cells : (Cell → Entry) → ℕ → Finset Cell) (A : Cell → Entry) (t : ℕ) :
    seen (plan cells) A t = (range t).biUnion (cells A) := by
  ext p
  simp only [mem_seen, plan, mem_toList, mem_biUnion, mem_range]

/-- The same rule works for every unknown legal input. Cost counts repeated
addresses in the real transcript, while the affordability condition only
counts distinct requested cells in the ideal plan. -/
theorem compile {ok : (Cell → Entry) → Prop} {cells : (Cell → Entry) → ℕ → Finset Cell}
    {answer : (Cell → Entry) → Result} {T : ℕ}
    (caus : Causal ok (plan cells) answer T) (fallback : Result) (Q : ℕ) :
    ∃ (ask : Rule Cell Entry) (out : Transcript Cell Entry → Result),
      ∀ A, ok A →
        let tr := run ask (fun _ => A) T
        tr.length = T ∧ queryCount tr ≤ Q ∧
        (((range T).biUnion (cells A)).card ≤ Q → out tr = answer A) := by
  let p := cached (plan cells)
  have causal : Causal ok p answer T := cached_causal caus
  let raw := queryRule ok p
  let read := readOutput fallback ok p answer T
  refine ⟨Paper01.Adaptive.capped raw Q, read, ?_⟩
  intro A hA
  refine ⟨run_length .., capped_budget .., ?_⟩
  intro affordable
  have paid : queryCount (run raw (fun _ => A) T) = ((range T).biUnion (cells A)).card := by
    rw [show raw = queryRule ok p from rfl, compiled_cost causal A hA]
    exact (cached_count (plan cells) A T).trans (congrArg Finset.card (seen_plan cells A T))
  rw [capped_run_eq_when_affordable raw Q _ T (paid.le.trans affordable)]
  exact compiled_output causal A hA fallback

#print axioms compile
end BinaryReduction.CrossOracleCompiler
