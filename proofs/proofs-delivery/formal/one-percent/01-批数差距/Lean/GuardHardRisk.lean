import GuardTraceRisk
import NearRiskCore

namespace Paper01.GuardHardRisk
open Finset NearSimulation NearBoards Adaptive NearModel HiddenPath.Search
open GuardReplay GuardTraceRisk
open scoped Classical
noncomputable section

variable {n r k : ℕ} [NeZero n] {t : ℕ → ℕ}

abbrev oracle (r k : ℕ) (t : ℕ → ℕ) (b : Bool) (w : World n) (_ : ℕ) (q : Cell n) : ℚ :=
  GuardPayoffs.guard r t k w.1 w.2 b q.1 q.2

theorem hard_value (h : Thresholds n r t) (inner : t 1<k) (hkn : k≤n)
    (hrn : r<n) (rounds B : ℕ) (hrounds : rounds ≤ 2*r) (ε p : ℝ) (hp : 0≤p)
    (first : (r:ℝ)*k/(n*n) ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ) * (sizes k t (a+1):ℝ) /
      (sizes k t a:ℝ) ≤ p)
    (sep : 2*ε < 1/(r:ℝ)) (ask : Rule (Cell n) ℚ)
    (decode : Transcript (Cell n) ℚ → Output .value n) :
    ((univ.filter (fun i : Bool × World n => Good (GuardPayoffs.guard r t k i.2.1 i.2.2 i.1)
      ε .value (decode (run (capped ask B) (oracle r k t i.1 i.2) rounds)))).card : ℝ) ≤
      (1/2 + (B:ℝ)*p) * Fintype.card (Bool × World n) := by
  let result (b : Bool) (w : World n) := decode (run (capped ask B) (oracle r k t b w) rounds)
  apply NearRiskCore.bit_bound (badWorlds r k t rounds B ask)
    (fun b w => Good (GuardPayoffs.guard r t k w.1 w.2 b) ε .value (result b w)) ((B:ℝ)*p)
    (risk_trace h inner.le hkn hrn rounds B hrounds p hp first ratio ask)
  intro w safe hw hs
  have same : result false w = result true w :=
    congrArg decode ((agrees h inner.le rounds B hrounds ask w safe false).symm.trans
      (agrees h inner.le rounds B hrounds ask w safe true))
  exact (GuardPayoffs.guard_separated h inner hkn w.1 w.2 ε _ sep hw) (same.symm ▸ hs)

theorem hard_gap (h : Thresholds n r t) (inner : t 1<k) (hkn : k≤n)
    (hrn : r<n) (rounds B : ℕ) (hrounds : rounds ≤ 2*r) (ε p : ℝ) (hp : 0≤p)
    (first : (r:ℝ)*k/(n*n) ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ) * (sizes k t (a+1):ℝ) /
      (sizes k t a:ℝ) ≤ p)
    (hc : 0 < 1-(r:ℝ)*ε) (ask : Rule (Cell n) ℚ)
    (decode : Transcript (Cell n) ℚ → Output .gap n) :
    ((univ.filter (fun w : World n => Good (GuardPayoffs.guard r t k w.1 w.2 false)
      ε .gap (decode (run (capped ask B) (oracle r k t false w) rounds)))).card : ℝ) ≤
      ((B:ℝ)*p + 1/((1-(r:ℝ)*ε)*(sizes k t (r-1):ℝ))) * Fintype.card (World n) := by
  classical
  let rule := capped ask B
  let so (w : World n) := decode (run rule (GuardReplay.sim r k t w) rounds)
  let wo (w : World n) := decode (run rule (oracle r k t false w) rounds)
  let weights (w : World n) := (so w).2.weight
  let c := 1-(r:ℝ)*ε
  let heavy := univ.filter (fun w : World n => c ≤ weights w (w.2 0))
  have hkey (w u : World n) (he : prefixKey (sizes k t) (2*r-1) w =
      prefixKey (sizes k t) (2*r-1) u) : GuardReplay.key k t (2*r) w = GuardReplay.key k t (2*r) u := by
    have hpos := h.positive
    rw [show 2*r = (2*r-1)+1 by omega]
    exact he
  have stable (w u : World n) (he : prefixKey (sizes k t) (2*r-1) w =
      prefixKey (sizes k t) (2*r-1) u) : weights w = weights u := by
    apply congrArg (fun z => (decode z).2.weight)
    exact run_eq_on_simulated_queries rule _ _ rounds (fun j hj q _ =>
      GuardReplay.prefix_answer h inner.le w u (lt_of_lt_of_le hj hrounds) le_rfl (hkey w u he) q)
  have cap : sizes k t (r-1) ≤ n :=
    (sizes_mono h inner.le 0 (r-1) (by omega) (by omega)).trans hkn
  have pos : 0 < sizes k t (r-1) := by
    have lower := sizes_mono h inner.le (r-1) r (Nat.sub_le ..) le_rfl
    have last : sizes k t r = 1 := by
      cases r with
      | zero => exact (Nat.lt_irrefl 0 h.positive).elim
      | succ r => exact h.last
    omega
  have tail := NearSampling.terminal_world_count r (sizes k t) h.positive (NeZero.pos n) cap pos
    weights (fun w => (so w).2.nonneg) (fun w => (so w).2.total) stable c hc
  apply NearRiskCore.search_bound (badWorlds r k t rounds B ask) heavy
    (fun w => Good (GuardPayoffs.guard r t k w.1 w.2 false) ε .gap (wo w))
    ((B:ℝ)*p) (1/(c*(sizes k t (r-1):ℝ))) (risk_trace h inner.le hkn hrn rounds B hrounds p hp first ratio ask) tail
  intro w good safe
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have eq : so w = wo w := congrArg decode (agrees h inner.le rounds B hrounds ask w safe false)
  change c ≤ (so w).2.weight (w.2 0)
  rw [eq]
  exact GuardPayoffs.guard_gap_mass h (by omega) w.1 w.2 ε (wo w).1 (wo w).2 good

#print axioms hard_gap
#print axioms hard_value
end
end Paper01.GuardHardRisk
