import CrossExplicitCompiler
import SingleLog.Area

/-! An interface from an omniscient, causal zero-error plan with bounded
per-input expected *distinct* cost to the paper's actual capped transcript
oracle. The plan, output function and law are fixed before the board. This
lemma is a compiler. Its hypotheses have to be established for the concrete
cumulative-specialist process. -/
namespace Paper01.SingleLog.Protocol
open Paper01.Adaptive Paper01.Upper.CausalCompiler
open BinaryReduction.CrossOracleCompiler BinaryReduction.CrossExplicitCompiler
open Finset
open scoped BigOperators

variable {Ω Cell Entry Answer : Type} [Fintype Ω] [Fintype Cell] [DecidableEq Cell]
noncomputable section

def distinct (cells : (Cell → Entry) → ℕ → Finset Cell) (A : Cell → Entry) (T : ℕ) : ℕ :=
  ((range T).biUnion (cells A)).card

omit [Fintype Ω] [Fintype Cell] in
/-- Untruncated form. Tape by tape the cached rule asks exactly the number
of distinct planned entries. Thus any expectation bound transfers with no
loss. This compiler requires causality just on the promised board class. -/
theorem zero_error_compiler
    (legal : (Cell → Entry) → Prop) (cells : Ω → (Cell → Entry) → ℕ → Finset Cell)
    (output : Ω → (Cell → Entry) → Answer) (fallback : Answer) (T : ℕ)
    (hcausal : ∀ z, Causal legal (plan (cells z)) (output z) T) :
    ∃ (ask : Ω → Rule Cell Entry) (decode : Ω → Transcript Cell Entry → Answer),
      ∀ A, legal A → ∀ z,
        let tr := run (ask z) (fun _ => A) T
        tr.length = T ∧ queryCount tr = distinct (cells z) A T ∧ decode z tr = output z A := by
  let P (z : Ω) := Paper01.Upper.CachedCompiler.cached (plan (cells z))
  let ask (z : Ω) := queryRule legal (P z)
  let decode (z : Ω) := readOutput fallback legal (P z) (output z) T
  refine ⟨ask,decode, ?_⟩
  intro A hA z
  have hum := Paper01.Upper.CachedCompiler.cached_causal (hcausal z)
  refine ⟨run_length .., ?_, compiled_output hum A hA fallback⟩
  rw [show ask z = queryRule legal (P z) from rfl, compiled_cost hum A hA]
  exact (Paper01.Upper.CachedCompiler.cached_count (plan (cells z)) A T).trans
    (congrArg Finset.card (seen_plan (cells z) A T))

theorem bounded_expected_plan
    (law : Ω → ℝ) (pay : (Cell → Entry) → Answer → Prop)
    (legal : (Cell → Entry) → Prop)
    (cells : Ω → (Cell → Entry) → ℕ → Finset Cell)
    (output : Ω → (Cell → Entry) → Answer) (defaultEntry : Entry) (T k : ℕ)
    (hk : 0 < k) (hp : ∀ z, 0 ≤ law z) (hprob : ∑ z, law z = 1)
    (hcausal : ∀ z, Causal (fun _ => True) (plan (cells z)) (output z) T)
    (hcorrect : ∀ A, legal A → ∀ z, pay A (output z A))
    (hmean : ∀ A, legal A → Area.mean law (fun z => (distinct (cells z) A T : ℝ)) ≤ k) :
    ∃ (ask : Ω → Rule Cell Entry) (decode : Ω → Transcript Cell Entry → Answer),
      ∀ A, legal A →
        (∀ z, let tr := run (ask z) (fun _ => A) T
              tr.length = T ∧ queryCount tr ≤ min (Fintype.card Cell) (3*k)) ∧
        (∃ affordable : Ω → Bool,
          (2:ℝ)/3 ≤ Area.mean law (fun z => if affordable z then 1 else 0) ∧
          ∀ z, affordable z = true → pay A (decode z (run (ask z) (fun _ => A) T))) := by
  classical
  let Q := min (Fintype.card Cell) (3*k)
  let ask (z : Ω) := rule defaultEntry (cells z) Q
  let decode (z : Ω) := read defaultEntry (output z)
  refine ⟨ask, decode, ?_⟩
  intro A hA
  have laws (z : Ω) := explicit_run (hcausal z) defaultEntry Q A
  refine ⟨fun z => ⟨(laws z).1, (laws z).2.1⟩, ?_⟩
  refine ⟨fun z => decide (distinct (cells z) A T ≤ 3*k), ?_, ?_⟩
  · have H := Area.mass_within_budget (show 0 < (k:ℝ) by exact_mod_cast hk) hp hprob
        (fun z => (show (0:ℝ) ≤ distinct (cells z) A T by positivity)) (hmean A hA)
    convert H using 1
    congr 1
    funext z
    simp only [decide_eq_true_eq]
    norm_cast
  · intro z hz
    have h3 : distinct (cells z) A T ≤ 3*k := of_decide_eq_true hz
    have hall : distinct (cells z) A T ≤ Fintype.card Cell := card_le_univ _
    change pay A (read defaultEntry (output z) _)
    rw [(laws z).2.2 (le_min hall h3)]
    exact hcorrect A hA z

#print axioms bounded_expected_plan
#print axioms zero_error_compiler
end
end Paper01.SingleLog.Protocol
