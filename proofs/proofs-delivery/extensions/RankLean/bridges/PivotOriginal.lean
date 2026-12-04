import Controller
import IntervalSolver
import RankCheck.PivotEnd

/-! Realize the exact-rank decision tree as a rule and decoder in the
archived, rational-answer transcript model of the paper. -/
namespace RankCheck.OriginalPivot
open Paper01.Adaptive Paper01.Upper.IntervalSolver RankCheck.PivotAlgorithm
open RankCheck.OriginalBatch

variable {X O : Type}

noncomputable def recover (batch : List (X × ℝ)) (c : X) : ℝ :=
  open Classical in if h : ∃ y, (c,y) ∈ batch then Classical.choose h else 0

theorem recover_batch (s : Finset X) (A : X → ℝ) :
    recover (s.toList.map fun i => (i,A i)) = mask s A := by
  classical
  funext c
  have memb (y : ℝ) : (c,y) ∈ s.toList.map (fun i => (i,A i)) ↔ c ∈ s ∧ A c = y := by
    constructor
    · intro h
      obtain ⟨i,hi,eqp⟩ := List.mem_map.mp h
      have h₁ : i = c := congrArg Prod.fst eqp
      have h₂ : A i = y := congrArg Prod.snd eqp
      subst c
      exact ⟨by simpa using hi,h₂⟩
    · rintro ⟨hc,rfl⟩
      exact List.mem_map.mpr ⟨c,by simpa using hc,rfl⟩
  by_cases hc : c ∈ s
  · have he : ∃ y, (c,y) ∈ s.toList.map (fun i => (i,A i)) := ⟨A c,(memb _).mpr ⟨hc,rfl⟩⟩
    simp only [recover, dif_pos he, mask, if_pos hc]
    exact ((memb _).mp (Classical.choose_spec he)).2.symm
  · have he : ¬ ∃ y, (c,y) ∈ s.toList.map (fun i => (i,A i)) :=
      fun ⟨y,hy⟩ => hc ((memb y).mp hy).1
    simp only [recover, dif_neg he, mask, if_neg hc]

noncomputable def addresses : Plan X O → List X
  | .done _ => []
  | .batch s _ => s.toList

noncomputable def advance : Plan X O → List (X × ℝ) → Plan X O
  | .done v, _ => .done v
  | .batch _ next, batch => next (recover batch)

def result (fallback : O) : Plan X O → O
  | .done v => v
  | .batch _ _ => fallback

noncomputable def machine (fallback : O) (initial : Plan X O) :
    Controller X ℝ (Plan X O) O := ⟨initial, addresses, advance, result fallback⟩

noncomputable def forward (A : X → ℝ) : Plan X O → Plan X O
  | .done v => .done v
  | .batch s next => next (mask s A)

theorem true_advance (A : X → ℝ) (s : Plan X O) :
    advance s ((addresses s).map fun c => (c,A c)) = forward A s := by
  cases s with
  | done _ => rfl
  | batch _ _ => simp only [addresses, advance, recover_batch, forward]

theorem forward_laws (A : X → ℝ) (s : Plan X O) :
    (execute A (forward A s)).output = (execute A s).output ∧
    (execute A (forward A s)).rounds = (execute A s).rounds - 1 ∧
    (addresses s).length + (execute A (forward A s)).cost = (execute A s).cost := by
  cases s <;> simp [execute, forward, addresses]

/-- Padded execution through a public number of rounds costs precisely the
sum of the queried cells. After the selected leaf all batches are empty. -/
theorem padded_run (A : X → ℝ) (fallback : O) (p : Plan X O) (b : ℕ)
    (enough : (execute A p).rounds ≤ b) :
    let M := machine fallback p
    M.decode (state M A b) = (execute A p).output ∧ work M A b = (execute A p).cost := by
  let M := machine fallback p
  have inv (k : ℕ) :
      let s := state M A k
      (execute A s).output = (execute A p).output ∧
      (execute A s).rounds = (execute A p).rounds - k ∧
      work M A k + (execute A s).cost = (execute A p).cost := by
    induction k with
    | zero => simp [state, work, M, machine]
    | succ k ih =>
      let s := state M A k
      have hn : state M A (k+1) = forward A s := true_advance A s
      have ⟨ho, hround, hc⟩ := forward_laws A s
      change (execute A s).output = _ ∧ (execute A s).rounds = _ ∧ _ + (execute A s).cost = _ at ih
      dsimp only
      rw [hn]
      refine ⟨ho.trans ih.1, ?_, ?_⟩
      · omega
      · change work M A k + (addresses s).length + (execute A (forward A s)).cost = _
        omega
  have ⟨out,rounds,cost⟩ := inv b
  generalize hs : state M A b = s at out rounds cost
  change result fallback (state M A b) = _ ∧ work M A b = _
  rw [hs]
  cases s with
  | done v =>
    change v = _ at out
    change _ + 0 = _ at cost
    exact ⟨out, by omega⟩
  | batch cells next =>
    change (_ : ℕ) + 1 = (execute A p).rounds - b at rounds
    omega

/-- One rule and joint decoder, chosen before the input, read at most
2nr(r+2) rational entries in 2r batches and solve every real-rank-r input. -/
theorem joint_end_to_end (n r : ℕ) [NeZero n] :
    ∃ (ask : Rule (Fin n × Fin n) ℚ)
      (decode : Transcript (Fin n × Fin n) ℚ → Output (Fin n) (Fin n)),
    ∀ A : Matrix (Fin n) (Fin n) ℚ,
      let real : Matrix (Fin n) (Fin n) ℝ := fun i j => (A i j : ℝ)
      real.rank ≤ r →
        let tr := run ask (fun _ c => A c.1 c.2) (2*r)
        let o := decode tr
        fullGap real o.row o.col ≤ 0 ∧ o.estimate = gameValue real ∧
          queryCount tr ≤ 2*n*r*(r+2) := by
  let p : Plan (Fin n × Fin n) (Output (Fin n) (Fin n)) := queryPlan r
  let fallback := (sparseSolver : Solver (Fin n) (Fin n)).solve 0
  let M := machine fallback p
  let N := convertAnswers M (fun q : ℚ => (q : ℝ))
  refine ⟨rule N, decoder N, ?_⟩
  intro A real hr
  let Aq := fun c : Fin n × Fin n => A c.1 c.2
  let Ar := fun c : Fin n × Fin n => real c.1 c.2
  let e := execute Ar p
  obtain ⟨hcert, hround, hcost⟩ := joint_all r real hr
  change Correct real e.output at hcert
  obtain ⟨hp,hq⟩ := padded_run Ar fallback p (2*r) hround
  have decodeOk : decoder N (run (rule N) (fun _ => Aq) (2*r)) = e.output := by
    rw [decoder_run]
    change M.decode (state (convertAnswers M _) Aq _) = _
    rw [convert_state]
    exact hp
  have costOk : queryCount (run (rule N) (fun _ => Aq) (2*r)) = e.cost := by
    rw [queryCount_run]
    exact (convert_work M _ Aq _).trans hq
  dsimp only
  change fullGap real _ _ ≤ 0 ∧ _ = _ ∧ queryCount (run (rule N) (fun _ => Aq) (2*r)) ≤ _
  rw [decodeOk, costOk]
  have lo : lower real e.output.row e.output.estimate := hcert.2
  have hi : upper real e.output.col e.output.estimate := by
    intro i
    simpa only [mean, mul_comm] using hcert.1 i
  let bound : Paper01.Upper.IntervalSolver.State (Fin n) (Fin n) :=
    ⟨e.output.estimate, e.output.estimate, e.output.row, e.output.col⟩
  have hg := output_guarantee (A := real) (b := bound) (s := 0) ⟨lo,hi⟩
    (by simp [width, bound])
  have hv := bounds_value lo hi
  refine ⟨hg.1, le_antisymm hv.1 hv.2, ?_⟩
  apply hcost.trans
  simp only [Fintype.card_fin]
  nlinarith

end RankCheck.OriginalPivot
