import Endpoint14.CachedCompiler
import Endpoint14.ReplayPhase

/-! A fixed-tape arbitrary list-query rule may repeat addresses. Normalize it
to the historical cached compiler's history-only rule. The decoder recovers
the *entire* original transcript (including repeated answers in their original
positions). The number of addresses submitted by the normalized rule is
exactly the original number of distinct purchases. -/
namespace Endpoint14.Dedup

open Paper01.Adaptive Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open Endpoint14.ReplayPhase
open scoped Classical

variable {Cell Answer : Type}

/-- The offline plan is simply the batch selected by an arbitrary rule
when run on the given fixed table. -/
def plan (ask : Rule Cell Answer) (A : Cell → Answer) (t : ℕ) : List Cell :=
  ask t (run ask (fun _ => A) t)

theorem causal (ask : Rule Cell Answer) (T : ℕ) :
    Causal (fun _ => True) (plan ask) (fun A => run ask (fun _ => A) T) T := by
  constructor
  · intro A B _ _ t _ past
    exact congrArg (ask t) (run_eq_on_simulated_queries ask (fun _ => A) (fun _ => B) t past)
  · intro A B _ _ past
    exact run_eq_on_simulated_queries ask (fun _ => A) (fun _ => B) T past

/-- The next batch consists of the distinct new purchases of the original
batch. This compiled rule takes only the observed answers as input. -/
noncomputable def normalized (ask : Rule Cell Answer) : Rule Cell Answer :=
  queryRule (fun _ => True) (cached (plan ask))

noncomputable def decode (ask : Rule Cell Answer) (T : ℕ) :
    Transcript Cell Answer → Transcript Cell Answer :=
  readOutput [] (fun _ => True) (cached (plan ask)) (fun A => run ask (fun _ => A) T) T

theorem replay (ask : Rule Cell Answer) (T : ℕ) (A : Cell → Answer) :
    decode ask T (run (normalized ask) (fun _ => A) T) = run ask (fun _ => A) T :=
  compiled_output (cached_causal (causal ask T)) A trivial []

private theorem seen_addresses (ask : Rule Cell Answer) (A : Cell → Answer) (t : ℕ) :
    seen (plan ask) A t = (addresses (run ask (fun _ => A) t)).toFinset := by
  induction t with
  | zero => simp [seen,run,addresses]
  | succ t ih =>
    rw [seen,ih,addresses_succ,List.toFinset_append]
    exact Finset.union_comm _ _

theorem exact_purchases (ask : Rule Cell Answer) (T : ℕ) (A : Cell → Answer) :
    queryCount (run (normalized ask) (fun _ => A) T) =
      distinctQueries (run ask (fun _ => A) T) := by
  rw [normalized,compiled_cost (cached_causal (causal ask T)) A trivial,cached_count]
  exact congrArg Finset.card (seen_addresses ask A T)

end Endpoint14.Dedup
