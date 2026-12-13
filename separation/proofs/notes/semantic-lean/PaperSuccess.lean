import FirstReadNormalForm
import NearRiskCore
import PaperTrace
import NearBoardGame

/-! Hard-budget success probabilities for estimators and both search tasks
in the nested-column family, using one simultaneous bad event for both games.
The factor two in the risk is independent of the depth. Decoders see the rational
answers to their own adaptively chosen batches. -/
namespace Paper01.PaperSix
open Finset Paper01.Adaptive Paper01.NearSimulation Paper01.NearBoards
open Paper01.NearModel HiddenPath.Search
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]
private abbrev Pair (n : ℕ) := Mixed (Fin n) × Mixed (Fin n)

private theorem weak_search (r : ℕ) (sizes : ℕ → ℕ) (h : Thresholds n r sizes)
    (hrn : r<n) (rounds B : ℕ) (hr : rounds ≤ 2*r-1)
    (p : ℝ) (hp : 0≤p)
    (ratio : ∀ a < r, (2:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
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
    (ratio : ∀ a < r, (2:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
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
    (ratio : ∀ a < r, (2:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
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
    (ratio : ∀ a < r, (2:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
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
end Paper01.PaperSix

/-! The first-read rule of FirstReadNormalForm.normalize issues distinct
addresses even on simulated histories. In particular no stationarity
assumption on the oracle is needed to identify the charge before a miss. -/
namespace Paper01.PaperSix
open Paper01.Adaptive Paper01.FirstReadNormalForm
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler

variable {C V : Type} [DecidableEq C]

private theorem recorded (plan : Plan C V) (A : Board C V) (t : ℕ) :
    addresses (rounds plan A t) = seen plan A t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [addresses, rounds, seen, ih, Function.comp_def]

/-- The batch is fresh for *every* history, including infeasible histories. -/
theorem cached_fresh (plan : Plan C V) (B t : ℕ) (h : Transcript C V) :
    let batch := capped (queryRule (fun _ => True) (cached plan)) B t h
    batch.Nodup ∧ Disjoint (addresses h) batch.toFinset := by
  classical
  dsimp only
  unfold capped
  split
  · unfold queryRule
    split
    · rename_i ok
      rw [← congrArg addresses ok.choose_spec.2, recorded, cached_seen]
      simp only [cached, Finset.nodup_toList, Finset.toList_toFinset, true_and]
      exact disjoint_sdiff_self_right
    · simp
  · simp

/-- Every prefix of the budgeted first-read compiler, even against a
time-dependent simulator, pays exactly once per recorded cell. -/
theorem cached_history_cost (ask : Rule C V) (B : ℕ) (oracle : ℕ → C → V) (t : ℕ) :
    let pay := capped (queryRule (fun _ => True) (cached (planOf ask))) B
    let h := run pay oracle t
    queryCount h = (addresses h).card := by
  let pay := capped (queryRule (fun _ => True) (cached (planOf ask))) B
  change queryCount (run pay oracle t) = (addresses (run pay oracle t)).card
  induction t with
  | zero => simp [run, queryCount, addresses]
  | succ t ih =>
    let h := run pay oracle t
    have fresh : (pay t h).Nodup ∧ Disjoint (addresses h) (pay t h).toFinset :=
      cached_fresh (planOf ask) B t h
    rw [queryCount_succ, ih, run, addresses, List.map_map]
    change (pay t h).length + (addresses h).card =
      (addresses h ∪ ((pay t h).map id).toFinset).card
    rw [List.map_id, Finset.card_union_of_disjoint fresh.2, List.toFinset_card_of_nodup fresh.1,
      Nat.add_comm]

#print axioms cached_history_cost

/-- A single compiler gives the three properties simultaneously. Its
realized output is unchanged, its total charge on every fixed input
equals the distinct-address count, and every capped simulated prefix
issued by that same query rule pays only for new addresses. -/
theorem normalize_simulation {Tape : Type*} {Result : Type}
    (ask : Tape → Rule C V) (decode : Tape → Transcript C V → Result) (T : ℕ) :
    ∃ (pay : Tape → Rule C V) (read : Tape → Transcript C V → Result), ∀ τ,
      (∀ A, let raw := run (ask τ) (fun _ => A) T
            let paid := run (pay τ) (fun _ => A) T
            read τ paid = decode τ raw ∧ queryCount paid = (addresses raw).card) ∧
      (∀ B oracle t, let h := run (capped (pay τ) B) oracle t
                     queryCount h = (addresses h).card) ∧
      (∀ B t h, let next := capped (pay τ) B t h
                next.Nodup ∧ Disjoint (addresses h) next.toFinset) := by
  classical
  let ok : Board C V → Prop := fun _ => True
  let plan := fun τ => cached (planOf (ask τ))
  let ans := fun τ A => decode τ (run (ask τ) (fun _ => A) T)
  have caus (τ : Tape) : Causal ok (plan τ) (ans τ) T := by
    apply cached_causal
    constructor
    · intro A A' _ _ t _ h
      exact congrArg (ask τ t)
        (run_eq_on_simulated_queries (ask τ) (fun _ => A) (fun _ => A') t h)
    · intro A A' _ _ h
      exact congrArg (decode τ)
        (run_eq_on_simulated_queries (ask τ) (fun _ => A) (fun _ => A') T h)
  refine ⟨fun τ => queryRule ok (plan τ),
          fun τ => readOutput (decode τ []) ok (plan τ) (ans τ) T, ?_⟩
  intro τ
  refine ⟨?_, cached_history_cost (ask τ), cached_fresh (planOf (ask τ))⟩
  intro A
  exact ⟨compiled_output (caus τ) A trivial (decode τ []),
    (compiled_cost (caus τ) A trivial).trans ((cached_count (planOf (ask τ)) A T).trans
      (congrArg Finset.card (seen_eq (ask τ) A T)))⟩

#print axioms normalize_simulation

end Paper01.PaperSix
