import SingleLog.RectangleRun

/-! Expected and hard-cap costs of the same alternating-rectangle execution.
The raw run supplies the two marginal violation moments. The corrected run
supplies the paid transcript. Both use the same board and tape. -/
namespace Paper01.SingleLog.RectangleMean
open Paper01.Adaptive Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open BinaryReduction.CrossOracleCompiler Finset RectangleRun
open scoped BigOperators

noncomputable section
variable {n : ℕ} {S D Y : Type}

/-- A history-only rule with repeated addresses removed before each batch. -/
def ask (F : Algorithm n S D Y) : Rule (Cell n) ℚ :=
  queryRule (fun _ => True) (cached (plan F.batch))

def paid (F : Algorithm n S D Y) (A : Table n) (t : ℕ) : ℕ :=
  queryCount (run (ask F) (fun _ => A) (2*t+1))

theorem paid_eq_distinct (F : Algorithm n S D Y) (A : Table n) (t : ℕ) :
    paid F A t = Protocol.distinct F.batch A (2*t+1) := by
  rw [paid, ask, compiled_cost (cached_causal (F.causal (2*t+1))) A trivial]
  exact (cached_count (plan F.batch) A _).trans (congrArg Finset.card (seen_plan F.batch A _))

private theorem paid_le_table (F : Algorithm n S D Y) (A : Table n) (t : ℕ) :
    paid F A t ≤ n*n := by
  rw [paid_eq_distinct]
  simpa only [Protocol.distinct, Fintype.card_prod, Fintype.card_fin] using
    card_le_univ ((range (2*t+1)).biUnion (F.batch A))

/-- The pre-batch cap preserves the last local output on affordable tapes.
The decoder uses only the transcript and the fixed tape. -/
theorem truncated_run (F : Algorithm n S D Y) (A : Table n) (t Q : ℕ) :
    let tr := run (capped (ask F) Q) (fun _ => A) (2*t+1)
    tr.length = 2*t+1 ∧ queryCount tr ≤ Q ∧
      (paid F A t ≤ Q →
        readOutput F.defaultOutput (fun _ => True) (cached (plan F.batch))
          (F.answer (2*t+1)) (2*t+1) tr = F.output (F.stage A t) (F.moves (F.stage A t) A)) := by
  refine ⟨run_length .., capped_budget .., ?_⟩
  intro h
  rw [capped_run_eq_when_affordable (ask F) Q _ _ h]
  exact (compiled_output (cached_causal (F.causal (2*t+1))) A trivial F.defaultOutput).trans
    (F.last_rectangle A t).2

def seedSize (n d : ℕ) : ℕ := ⌈Real.sqrt ((n:ℝ)*d)⌉₊

/-- Fix the input before averaging over the finite tape law. The two
marginal moments concern the raw trajectory. Both conclusions refer to
queryCount of the corrected run. -/
theorem corrected_expected_paid {Ω : Type} [Fintype Ω] (law : Ω → ℝ)
    (F : Ω → Algorithm n S D Y) (g : Ω → S → Table n → D)
    (test : Ω → S → Table n → Prop) (A : Table n) (t K d : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hKt : K*t ≤ d)
    (hp : ∀ w, 0 ≤ law w) (hprob : ∑ w, law w = 1)
    (same : ∀ w s M, ¬test w s M → g w s M = (F w).compute s M)
    (nested : ∀ w a, a ≤ t → (F w).rectangle ((F w).stage A a) ⊆
      (F w).rectangle ((F w).stage A t))
    (rowK : ∀ w a, a < t → ((F w).rowSupport ((F w).moves ((F w).stage A a) A)).card ≤ K)
    (colK : ∀ w a, a < t → ((F w).colSupport ((F w).moves ((F w).stage A a) A)).card ≤ K)
    (vRow vCol : Ω → ℕ)
    (rows : ∀ w, ((F w).rows ((F w).stage A t)).card ≤ seedSize n d + vRow w)
    (cols : ∀ w, ((F w).cols ((F w).stage A t)).card ≤ seedSize n d + vCol w)
    (rMoment : Area.mean law (fun w => (vRow w : ℝ)^2) ≤ 2*n*d)
    (cMoment : Area.mean law (fun w => (vCol w : ℝ)^2) ≤ 2*n*d)
    [∀ w, Decidable ((F w).triggered (test w) A t)]
    (rare : Area.mean law (fun w => if (F w).triggered (test w) A t then 1 else 0) ≤
      1/(8*(2*(n:ℝ))^3)) :
    Area.mean law (fun w => (paid ((F w).withCompute (g w)) A t : ℝ)) ≤ 15*n*d ∧
      (2:ℝ)/3 ≤ Area.mean law (fun w =>
        if paid ((F w).withCompute (g w)) A t ≤ min (n*n) (45*n*d) then 1 else 0) := by
  let charge (w : Ω) := paid ((F w).withCompute (g w)) A t
  have scan : 2*n*K*t ≤ 2*n*d := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*n) hKt
  have bound (w : Ω) : (charge w : ℝ) ≤
      ((seedSize n d:ℝ)+vRow w)*((seedSize n d:ℝ)+vCol w) + 2*n*d +
        (n:ℝ)^2*(if (F w).triggered (test w) A t then 1 else 0) := by
    have path := (F w).corrected_cost (g w) (test w) (same w) A t K
      (nested w) (rowK w) (colK w)
    have path' : charge w ≤ (seedSize n d+vRow w)*(seedSize n d+vCol w) + 2*n*d +
        (if (F w).triggered (test w) A t then n*n else 0) := by
      dsimp only [charge]
      rw [paid_eq_distinct]
      exact path.trans (Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul (rows w) (cols w)) scan) _)
    by_cases h : (F w).triggered (test w) A t
    · simp only [if_pos h, mul_one, sq] at path' ⊢
      exact_mod_cast path'
    · simp only [if_neg h, mul_zero, add_zero] at path' ⊢
      exact_mod_cast path'
  have h := Area.joint_accounting (fun w => (F w).triggered (test w) A t)
    (m := (seedSize n d:ℝ)) (n := (n:ℝ)) (d := (d:ℝ))
    (a := fun w => (vRow w:ℝ)) (b := fun w => (vCol w:ℝ)) (cost := fun w => (charge w:ℝ))
    (by exact_mod_cast hn) (by exact_mod_cast hd) hp hprob (fun w => Nat.cast_nonneg _)
    rMoment cMoment (Area.initial_sample_square hn hd) rare bound
  refine ⟨h.1, ?_⟩
  have cond (w : Ω) : ((charge w:ℝ) ≤ 45*n*d) ↔ charge w ≤ min (n*n) (45*n*d) := by
    constructor
    · intro b
      exact le_min (paid_le_table _ A t) (by exact_mod_cast b)
    · intro b
      exact_mod_cast b.trans (min_le_right (n*n) (45*n*d))
  simpa only [cond, charge] using h.2

#print axioms corrected_expected_paid
#print axioms truncated_run
end
end Paper01.SingleLog.RectangleMean
