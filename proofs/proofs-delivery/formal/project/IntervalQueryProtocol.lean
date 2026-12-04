import CausalComposition
import CachedCompiler
import SparseOuter

/-! Adaptive bracket optimization with stage plans compiled into the exact
history-only entry model of §8. Correctness and cost refer to a single
run, with all repeated cells cached, even across different stages. -/
namespace Paper01.Upper.IntervalQueryProtocol

open Paper01.Adaptive Finset IntervalSolver StageBudget
open scoped Classical
noncomputable section

abbrev B (n : ℕ) := (Fin n × Fin n) → ℚ
abbrev S (n : ℕ) := IntervalSolver.State (Fin n) (Fin n)
abbrev Raw (n : ℕ) := (Fin n → ℝ) ⊕ (Fin n → ℝ)
abbrev Aof {n : ℕ} (A : B n) (i j : Fin n) : ℝ := A (i,j)

variable {n : ℕ}

def pack (x : Mix (Fin n)) : Raw n → Reply (Fin n) (Fin n)
  | .inl a => .inl (SparseOuter.asMix x a)
  | .inr a => .inr (SparseOuter.asMix x a)

def change (x : Mix (Fin n)) (ans : ℕ → S n → B n → Raw n) (i : ℕ) (st : S n) (A : B n) :=
  update st (pack x (ans i st A))

def visited (x : Mix (Fin n)) (ans : ℕ → S n → B n → Raw n) (A : B n) :=
  CausalCompiler.stateAt (initial x x) (change x ans) A

theorem visited_width (x : Mix (Fin n)) (ans : ℕ → S n → B n → Raw n) (A : B n) (i : ℕ) :
    IntervalSolver.width (visited x ans A i) = StageBudget.width i := by
  induction i with
  | zero => simp [visited, CausalCompiler.stateAt, initial, IntervalSolver.width, StageBudget.width]
  | succ i ih =>
    change IntervalSolver.width (update (visited x ans A i) _) = _
    rw [IntervalSolver.update_width, ih]
    simp [StageBudget.width, pow_succ]

theorem valid_pack (x : Mix (Fin n)) (A : B n) (st : S n) (i : ℕ) (r : Raw n)
    (hε : error st = tolerance i)
    (hr : SparseOuter.gives (Aof A) (midpoint st) (tolerance i) r) :
    good (Aof A) st (pack x r) := by
  cases r with
  | inl a =>
    obtain ⟨ha,hbound⟩ := hr
    simpa only [pack, SparseOuter.asMix, dif_pos ha, good, lower, mean, hε] using hbound
  | inr a =>
    obtain ⟨ha,hbound⟩ := hr
    simpa only [pack, SparseOuter.asMix, dif_pos ha, good, upper, mean, hε, mul_comm (a _)]
      using hbound

/-- Simultaneous entry-rule realization, approximation and resource bound.
The local stage specification will be discharged by the sparse query protocol. -/
theorem assemble [Nonempty (Fin n)] (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (ok : B n → Prop) (u : ∀ A, ok A → ∀ i j, Aof A i j ∈ Set.Icc 0 1)
    (x : Mix (Fin n)) (P : ℕ → S n → CausalCompiler.Plans (Fin n × Fin n) ℚ)
    (ans : ℕ → S n → B n → Raw n)
    (caus : ∀ i st, CausalCompiler.Causal (fun _ => True) (P i st) (ans i st)
      (trialBatches 2 2 4 i))
    (ansOK : ∀ i st A, ok A → SparseOuter.gives (Aof A) (midpoint st) (tolerance i) (ans i st A))
    (budget : ∀ i st A, ok A → (↑(∑ j ∈ range (trialBatches 2 2 4 i), (P i st A j).length) : ℝ)
      ≤ SparseCostScale.costEnvelope n d (tolerance i)) :
    ∃ (T : ℕ) (rule : Rule (Fin n × Fin n) ℚ)
      (out : Transcript (Fin n × Fin n) ℚ → S n),
      (T:ℝ) ≤ SparseOuter.roundsBound s ∧ ∀ A, ok A →
        let tr := run rule (fun _ => A) T
        let z := out tr
        fullGap (Aof A) z.row z.col ≤ s ∧ |midpoint z - gameValue (Aof A)| ≤ s/2 ∧
          (queryCount tr:ℝ) ≤ min ((n:ℝ)^2) (SparseOuter.entriesBound n d s) := by
  let l := trialBatches 2 2 4
  let N := stages s hs
  let T := CausalCompiler.totalRounds l N
  let plan := CausalCompiler.composedPlan (initial x x) l P (change x ans) N
  have H (i : ℕ) (st : S n) : CausalCompiler.Causal (fun _ => True) (P i st)
      (change x ans i st) (l i) := by
    refine ⟨(caus i st).next, ?_⟩
    intro A B a b h
    unfold change
    rw [(caus i st).final A B a b h]
  have combined := CausalCompiler.stages_causal (fun _ => True) (initial x x) l P (change x ans) H N
  obtain ⟨rule,out,impl⟩ := CachedCompiler.compile combined (initial x x)
  refine ⟨T, rule, out, ?_, ?_⟩
  · dsimp only [T, CausalCompiler.totalRounds]
    rw [Nat.cast_sum]
    exact rounded_batch_bound 2 2 hs hs1 (by norm_num : (0:ℝ) ≤ 4)
  · intro A ho
    dsimp only
    obtain ⟨output,charged⟩ := impl A trivial
    rw [output]
    have sound_at (i : ℕ) : sound (Aof A) (visited x ans A i) := by
      induction i with
      | zero => exact sound_initial (u A ho) x x
      | succ j ih =>
        apply update_sound ih
        apply valid_pack x A (visited x ans A j) j _ _ (ansOK j _ A ho)
        change IntervalSolver.width (visited x ans A j)/8 = StageBudget.width j/8
        rw [visited_width]
    have hw : IntervalSolver.width (visited x ans A N) ≤ s :=
      (visited_width x ans A N).le.trans (stopped hs)
    have win := output_guarantee (sound_at N) hw
    refine ⟨win.1, win.2, le_min ?_ ?_⟩
    · have hsize := charged.trans (min_le_left ..)
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq] using
        (show ((queryCount (run rule (fun _ => A) T) : ℕ) : ℝ) ≤ (Fintype.card (Fin n × Fin n) : ℝ) by
          exact_mod_cast hsize)
    · have hraw := charged.trans (min_le_right ..)
      have hcost : (↑(∑ j ∈ range T, (plan A j).length) : ℝ) ≤ SparseOuter.entriesBound n d s := by
        dsimp only [T, plan]
        rw [CausalCompiler.stages_cost, Nat.cast_sum]
        apply (sum_le_sum (fun j _ => budget j _ A ho)).trans
        exact SparseCostScale.all_stages hd hs hs1
      exact (show ((queryCount (run rule (fun _ => A) T) : ℕ) : ℝ) ≤
        (↑(∑ j ∈ range T, (plan A j).length) : ℝ) by exact_mod_cast hraw).trans hcost

#print axioms assemble
end
end Paper01.Upper.IntervalQueryProtocol

