import NearRiskCore
import NearRiskTrace
import NearBoardGame

/-! Hard-budget success probabilities for estimators and both search tasks
in the nested-column family. Each decoder sees exactly the rational
answers to its own adaptively chosen batches. -/
namespace Paper01.NearRisk
open Finset Paper01.Adaptive Paper01.NearSimulation Paper01.NearBoards
open Paper01.NearModel HiddenPath.Search
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]
private abbrev Pair (n : ℕ) := Mixed (Fin n) × Mixed (Fin n)

private theorem weak_search (r : ℕ) (sizes : ℕ → ℕ) (h : Thresholds n r sizes)
    (hrn : r<n) (rounds B : ℕ) (hr : rounds ≤ 2*r-1)
    (p : ℝ) (hp : 0≤p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (c : ℝ) (hc : 0<c) (criterion : World n → Pair n → Prop)
    (forces : ∀ w x y, criterion w (x,y) → c ≤ y.weight (w.2 0))
    (ask : Rule (Cell n) ℚ) (decode : Transcript (Cell n) ℚ → Pair n) :
    ((univ.filter (fun w : World n => criterion w (decode
      (run (capped ask B) (fun _ => real r sizes false w) rounds)))).card : ℝ) ≤
      ((B:ℝ)*p + 1/(c*(sizes (r-1):ℝ))) * Fintype.card (World n) := by
  classical
  let rule := capped ask B
  let so (w : World n) := decode (run rule (sim r sizes w) rounds)
  let wo (w : World n) := decode (run rule (fun _ => real r sizes false w) rounds)
  let weights (w : World n) := (so w).2.weight
  let heavy := univ.filter (fun w : World n => c ≤ weights w (w.2 0))
  have stable (w u : World n) (eq : prefixKey sizes (2*r-1) w = prefixKey sizes (2*r-1) u) :
      weights w = weights u := by
    apply congrArg (fun z => (decode z).2.weight)
    exact same_simulated_prefix r sizes (fun _ _ ab br => h.mono ab br)
      rule w u rounds (2*r-1) hr le_rfl eq
  have cap : sizes (r-1) ≤ n := by
    rw [←h.start]
    exact h.mono (Nat.zero_le _) (Nat.sub_le ..)
  have pos : 0 < sizes (r-1) := by
    have e := h.mono (a:=r-1) (b:=r) (Nat.sub_le ..) le_rfl
    rw [h.last] at e
    omega
  have tail := NearSampling.terminal_world_count r sizes h.positive (NeZero.pos n) cap pos
    weights (fun w => (so w).2.nonneg) (fun w => (so w).2.total) stable c hc
  apply NearRiskCore.search_bound (badWorlds r sizes rounds B ask) heavy (fun w => criterion w (wo w))
    ((B:ℝ)*p) (1/(c*(sizes (r-1):ℝ))) (risk_trace r sizes h hrn rounds B hr p hp ratio ask) tail
  intro w good safe
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have eq : so w = wo w := congrArg decode (agrees h rounds B hr ask w safe false)
  change c ≤ (so w).2.weight (w.2 0)
  rw [eq]
  exact forces w (wo w).1 (wo w).2 good

theorem hard_gap (r : ℕ) (sizes : ℕ → ℕ) (h : Thresholds n r sizes) (hrn : r<n)
    (rounds B : ℕ) (hr : rounds ≤ 2*r-1) (ε p : ℝ) (hp : 0≤p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (pos : 0<1-(r:ℝ)*ε) (ask : Rule (Cell n) ℚ)
    (decode : Transcript (Cell n) ℚ → Output .gap n) :
    ((univ.filter (fun w : World n => Good (board r sizes w.1 w.2 false) ε .gap (decode
      (run (capped ask B) (fun _ => real r sizes false w) rounds)))).card : ℝ) ≤
      ((B:ℝ)*p + 1/((1-(r:ℝ)*ε)*(sizes (r-1):ℝ))) * Fintype.card (World n) :=
  weak_search r sizes h hrn rounds B hr p hp ratio _ pos
    (fun w a => Good (board r sizes w.1 w.2 false) ε .gap a)
    (fun w => gap_mass h w.1 w.2 ε) ask decode

theorem hard_ordinary (r : ℕ) (sizes : ℕ → ℕ) (h : Thresholds n r sizes) (hrn : r<n)
    (rounds B : ℕ) (hr : rounds ≤ 2*r-1) (ε p : ℝ) (hp : 0≤p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (pos : 0<1-2*(r:ℝ)*ε) (ask : Rule (Cell n) ℚ)
    (decode : Transcript (Cell n) ℚ → Output .ordinary n) :
    ((univ.filter (fun w : World n => Good (board r sizes w.1 w.2 false) ε .ordinary (decode
      (run (capped ask B) (fun _ => real r sizes false w) rounds)))).card : ℝ) ≤
      ((B:ℝ)*p + 1/((1-2*(r:ℝ)*ε)*(sizes (r-1):ℝ))) * Fintype.card (World n) :=
  weak_search r sizes h hrn rounds B hr p hp ratio _ pos
    (fun w a => Good (board r sizes w.1 w.2 false) ε .ordinary a)
    (fun w => ordinary_mass h w.1 w.2 ε) ask decode

theorem hard_value (r : ℕ) (sizes : ℕ → ℕ) (h : Thresholds n r sizes) (hrn : r<n)
    (rounds B : ℕ) (hr : rounds ≤ 2*r-1) (ε p : ℝ) (hp : 0≤p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (sep : 2*ε < 1/(r:ℝ)) (ask : Rule (Cell n) ℚ)
    (decode : Transcript (Cell n) ℚ → Output .value n) :
    ((univ.filter (fun i : Bool × World n => Good (board r sizes i.2.1 i.2.2 i.1) ε .value
      (decode (run (capped ask B) (fun _ => real r sizes i.1 i.2) rounds)))).card : ℝ) ≤
      (1/2 + (B:ℝ)*p) * Fintype.card (Bool × World n) := by
  classical
  let result (bit : Bool) (w : World n) :=
    decode (run (capped ask B) (fun _ => real r sizes bit w) rounds)
  apply NearRiskCore.bit_bound (badWorlds r sizes rounds B ask)
    (fun bit w => Good (board r sizes w.1 w.2 bit) ε .value (result bit w)) ((B:ℝ)*p)
    (risk_trace r sizes h hrn rounds B hr p hp ratio ask)
  intro w safe weak strong
  have same : result false w = result true w :=
    congrArg decode ((agrees h rounds B hr ask w safe false).symm.trans (agrees h rounds B hr ask w safe true))
  exact (separated h w.1 w.2 ε (result false w) sep weak) (same.symm ▸ strong)

#print axioms hard_gap
#print axioms hard_ordinary
#print axioms hard_value
end
end Paper01.NearRisk
