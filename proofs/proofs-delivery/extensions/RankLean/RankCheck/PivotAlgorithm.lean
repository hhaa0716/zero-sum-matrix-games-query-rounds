import RankCheck.PivotStep
import Mathlib.Data.Fintype.EquivFin

namespace RankCheck.PivotAlgorithm

open Matrix Finset RankCheck.Pivot

variable {U V : Type} [Fintype U] [Fintype V]

structure Output (U V : Type) [Fintype U] [Fintype V] where
  row : stdSimplex ℝ U
  col : stdSimplex ℝ V
  estimate : ℝ

def Correct (A : Matrix U V ℝ) (o : Output U V) :=
  Secures A o.row.val o.col.val o.estimate

structure Solver (U V : Type) [Fintype U] [Fintype V] where
  solve : Matrix U V ℝ → Output U V
  certificate : ∀ K, Correct K (solve K)
  rowSize : ∀ K, (univ.filter fun i => (solve K).row.val i ≠ 0).card ≤ K.rank + 1
  colSize : ∀ K, (univ.filter fun j => (solve K).col.val j ≠ 0).card ≤ K.rank + 1

inductive Plan (Cell Out : Type)
  | done (v : Out)
  | batch (s : Finset Cell) (next : (Cell → ℝ) → Plan Cell Out)

structure Execution (Out : Type) where
  output : Out
  rounds : ℕ
  cost : ℕ

noncomputable def mask {X : Type} (s : Finset X) (A : X → ℝ) (i : X) : ℝ :=
  open Classical in if i ∈ s then A i else 0

noncomputable def execute {X O : Type} (A : X → ℝ) : Plan X O → Execution O
  | .done o => ⟨o, 0, 0⟩
  | .batch s next =>
    let rest := execute A (next (mask s A))
    ⟨rest.output, rest.rounds + 1, s.card + rest.cost⟩

noncomputable def cross (a : U × V) : Finset (U × V) :=
  open Classical in univ.filter fun b => b.1 = a.1 ∨ b.2 = a.2

theorem cross_card (a : U × V) : (cross a).card ≤ Fintype.card V + Fintype.card U := by
  classical
  have h : cross a = ({a.1} ×ˢ (univ : Finset V)) ∪ (univ ×ˢ {a.2}) := by
    ext ⟨i,j⟩
    simp [cross, eq_comm]
  rw [h]
  simpa using Finset.card_union_le ({a.1} ×ˢ (univ : Finset V)) ((univ : Finset U) ×ˢ {a.2})

noncomputable def nextLabels (k : ℕ) : Fin (k+1) ≃ Fin k ⊕ Unit :=
  Fintype.equivOfCardEq (by simp)

/-- At most two batches per allowed pivot. On exhausting fuel the rank
promise itself makes the last interpolant exact, so no last scan is needed. -/
noncomputable def build (sol : Solver U V) : (fuel k : ℕ) → (Fin k → U) → (Fin k → V) →
    Matrix U V ℝ → Plan (U × V) (Output U V)
  | 0, _, rows, cols, saved => .done (sol.solve (prediction saved rows cols))
  | f+1, k, rows, cols, saved =>
    let K := prediction saved rows cols
    let o := sol.solve K
    let s := supportScan o.row.val o.col.val
    .batch s fun ans =>
      let bad := disagreements K s ans
      if hb : bad.Nonempty then
        let a := Classical.choose hb
        .batch (cross a) fun fresh =>
          build sol f (k+1) (appendLabel rows a.1 ∘ nextLabels k)
            (appendLabel cols a.2 ∘ nextLabels k) (insertCross saved a fresh)
      else .done o

/-- Correctness on *every* promised matrix for the actual sequence of
answer-masked queries. The same between-batch solver is used at every node. -/
theorem build_correct (sol : Solver U V) (A : Matrix U V ℝ) (fuel : ℕ) :
    ∀ (k : ℕ) (rows : Fin k → U) (cols : Fin k → V) (saved : Matrix U V ℝ),
      (A.submatrix rows cols).det ≠ 0 →
      (∀ p j, saved (rows p) j = A (rows p) j) →
      (∀ i p, saved i (cols p) = A i (cols p)) →
      A.rank ≤ k + fuel →
      Correct A (execute (fun a : U × V => A a.1 a.2)
        (build sol fuel k rows cols saved)).output := by
  classical
  induction fuel with
  | zero =>
    intro k rows cols saved hw hr hc hRank
    have hA : A = prediction saved rows cols :=
      (exact_at_rank A rows cols hw (by simpa using hRank)).trans
        (prediction_observable rows cols hr hc).symm
    change Correct A (sol.solve (prediction saved rows cols))
    exact (congrArg (fun X => Correct X (sol.solve (prediction saved rows cols))) hA).mpr
      (sol.certificate _)
  | succ f ih =>
    intro k rows cols saved hw hr hc hRank
    let real := fun a : U × V => A a.1 a.2
    let K := prediction saved rows cols
    let o := sol.solve K
    let s := supportScan o.row.val o.col.val
    let bad := disagreements K s (mask s real)
    have hK : K = prediction A rows cols := prediction_observable rows cols hr hc
    have read (a) (ha : a ∈ s) : mask s real a = A a.1 a.2 := by simp [mask, ha, real]
    have eqBad : bad = disagreements (prediction A rows cols) s real :=
      disagreements_invariant rows cols hr hc s (fun a h => read a h)
    rw [build, execute]
    dsimp only
    split_ifs with hb
    · change bad.Nonempty at hb
      let a := Classical.choose hb
      have ha : a ∈ bad := Classical.choose_spec hb
      have hm := Finset.mem_filter.mp (eqBad ▸ ha)
      have hnew := witness_grows_minor_reindex (nextLabels k) A rows cols hw a.1 a.2 hm.2
      have hread (i : U) (j : V) (h : i = a.1 ∨ j = a.2) :
          mask (cross a) real (i,j) = A i j := by
        have hs : (i,j) ∈ cross a := Finset.mem_filter.mpr ⟨mem_univ _,h⟩
        exact if_pos hs
      obtain ⟨hr',hc'⟩ := insertCross_reads rows cols hr hc a _ hread
      apply ih (k+1) _ _ _ hnew (fun p j => hr' (nextLabels k p) j)
        (fun i p => hc' i (nextLabels k p))
      omega
    · change ¬bad.Nonempty at hb
      have cert : Secures (prediction A rows cols) o.row.val o.col.val o.estimate := by
        rw [← hK]
        exact sol.certificate K
      have alt := verify_or_grow A rows cols hw o.row.val o.col.val o.estimate cert
      rcases alt with good | bad'
      · exact good.2
      · exact (hb (eqBad.symm ▸ bad'.1)).elim

end RankCheck.PivotAlgorithm
