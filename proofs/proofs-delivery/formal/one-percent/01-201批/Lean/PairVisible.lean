import PairAdaptive
import PairShell
import NoiseExploreBase

/-! The query list and its previously unqueried portion are measurable in
the geometry prefix available when the batch is selected, even after fixing
the full noise array. This includes the last batch, whose replies then use
the weak matrix. -/
namespace Paper01.PairAdaptive
open Adaptive NearSimulation PairBase
variable {n d r : ℕ} [NeZero n] [NeZero d] {t : ℕ → ℕ}

theorem trace_visible (anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a)
    (m : ℕ) (ask : Rule (Cell n) ℚ) (z : Noise n d) (u v : Labels n)
    {h j : ℕ} (hh : h ≤ j) (hj : j ≤ 2*r+1)
    (he : GuardReplay.key (t 0) t j u.1 = GuardReplay.key (t 0) t j v.1) :
    run ask (PairAdaptive.sim r t m (u,z)) h = run ask (PairAdaptive.sim r t m (v,z)) h := by
  apply run_eq_on_simulated_queries
  intro a ha q _
  have same := PairShell.prefix_answer
    (r:=r) (k:=t 0) (t:=t) (by simpa only [PairShell.Nested,PairShell.sizes_self] using anti)
    u.1 v.1 (u:=a) (v:=j) (lt_of_lt_of_le ha hh) hj he q
  simp only [PairAdaptive.sim,reply,if_pos (show a < 2*r+1 by omega),same]

theorem batch_visible (anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a)
    (m : ℕ) (ask : Rule (Cell n) ℚ) (B : ℕ) (z : Noise n d) (u v : Labels n)
    {j : ℕ} (hj : j ≤ 2*r+1)
    (he : GuardReplay.key (t 0) t j u.1 = GuardReplay.key (t 0) t j v.1) :
    batch r t m ask B z j u = batch r t m ask B z j v :=
  congrArg (capped ask B j) (trace_visible anti m (capped ask B) z u v le_rfl hj he)

theorem fresh_visible (anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a)
    (m : ℕ) (ask : Rule (Cell n) ℚ) (B : ℕ) (z : Noise n d) (u v : Labels n)
    {j : ℕ} (hj : j ≤ 2*r+1)
    (he : GuardReplay.key (t 0) t j u.1 = GuardReplay.key (t 0) t j v.1) :
    NoiseExposure.fresh (capped ask B) (reply r t m u) z j =
    NoiseExposure.fresh (capped ask B) (reply r t m v) z j := by
  have same (i) (hi : i ≤ j) :
      capped ask B i (run (capped ask B) (fun a q => reply r t m u a q (z q)) i) =
      capped ask B i (run (capped ask B) (fun a q => reply r t m v a q (z q)) i) :=
    congrArg (capped ask B i) (trace_visible anti m (capped ask B) z u v hi hj he)
  have seen : NoiseExposure.seen (capped ask B) (reply r t m u) z j =
      NoiseExposure.seen (capped ask B) (reply r t m v) z j := by
    ext q
    simp only [NoiseExposure.mem_seen]
    exact ⟨fun ⟨i,hi,hq⟩ => ⟨i,hi,(same i hi.le) ▸ hq⟩,
      fun ⟨i,hi,hq⟩ => ⟨i,hi,(same i hi.le).symm ▸ hq⟩⟩
  unfold NoiseExposure.fresh
  rw [same j le_rfl,seen]

#print axioms trace_visible
#print axioms batch_visible
#print axioms fresh_visible
end Paper01.PairAdaptive
