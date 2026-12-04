import ExtensionCheck.RegularScan
import ExtensionCheck.RegularUpper

/-! Appendix L. The size rule and matching rule for fixed degree are
constructed before the input; each runs in the finite adjacency-bit model. -/
namespace Paper01.Graph.RegularEndToEnd
open Finset RegularScan RegularUpper
variable {R C A B : Type}
set_option linter.unusedSectionVars false

def bind (cont : A → Tree R C B) : Tree R C A → Tree R C B
  | .done a => cont a
  | .col j next => .col j fun bits => bind cont (next bits)
  | .rows W next => .rows W fun bits => bind cont (next bits)

theorem run_bind (G : Board R C) (tree : Tree R C A) (cont : A → Tree R C B) :
    run G (bind cont tree) =
      let first := run G tree
      let last := run G (cont first.out)
      ⟨last.out, first.batches + last.batches, first.columns + last.columns,
        first.rowCount + last.rowCount⟩ := by
  induction tree with
  | done a => simp [bind, run]
  | col j next ih => simp [bind, run, ih, Nat.add_right_comm]
  | rows W next ih => simp [bind, run, ih, Nat.add_right_comm]

def finish (p : Plan R C) : Tree R C (Candidate C R) :=
  match p.ask with
  | none => .done (p.output fun _ => false)
  | some j => .col j fun bits => .done (p.output bits)

theorem finish_spec (G : Board R C) (p : Plan R C) :
    let z := run G (finish p)
    z.out = p.output (replies G p.ask) ∧
      z.batches ≤ 1 ∧ z.columns ≤ 1 ∧ z.rowCount = 0 := by
  obtain ⟨sz, ask, out⟩ := p
  cases ask <;> simp [finish, run] <;> rfl

variable [Fintype R] [Fintype C] [DecidableEq R] [Inhabited R]

noncomputable def fromRecord (d : ℕ) (st : Record R C) : Plan R C :=
  terminalPlan st.known (seen st) d

noncomputable def sizeRule (d k : ℕ) : Tree R C ℕ :=
  bind (fun st => .done (fromRecord d st).size) (scan d (k-d) start)

noncomputable def witnessRule (d k : ℕ) : Tree R C (Candidate C R) :=
  bind (fun st => finish (fromRecord d st)) (scan d (k-d) start)

def paid (z : Run A) (R C : Type) [Fintype R] [Fintype C] : ℕ :=
  Fintype.card R * z.columns + Fintype.card C * z.rowCount

/-- The first rule answers the size within 2(k-d) batches. The second
outputs a maximum matching after at most one further column, with explicit
pathwise linear entry budgets for fixed d,k. -/
theorem fixed_degree_upper [Nonempty C] (d k : ℕ) (hd : 0 < d) (hk : d < k)
    (G : Board R C) (regular : Degree G d) (budget : (active G).card ≤ k) :
    let size := run G (sizeRule d k)
    let matchRun := run G (witnessRule d k)
    Maximum (fun j r => G r j = true) matchRun.out ∧ matchRun.out.1.card = size.out ∧
      size.batches ≤ 2*(k-d) ∧ matchRun.batches ≤ 2*(k-d)+1 ∧
      paid size R C ≤ Fintype.card R*(k-d) + Fintype.card C*k ∧
      paid matchRun R C ≤ Fintype.card R*(k-d+1) + Fintype.card C*k := by
  let z := run G (scan d (k-d) start)
  let p := fromRecord d z.out
  let last := run G (finish p)
  obtain ⟨valid, hc, hb, hcols, hrows, hpaid⟩ :=
    regular_scan_upper d k hd hk G regular budget
  have h : Holds G z.out.known (seen z.out) := by
    intro j r
    rw [seen_eq valid j]
    simp [z, RegularScan.neighbors, and_comm]
  have good := terminal_correct z.out.known (seen z.out) d G h regular hc
  change Maximum _ (p.output (replies G p.ask)) ∧ _ = p.size at good
  obtain ⟨hout, hbLast, hcLast, hrLast⟩ := finish_spec G p
  change last.out = _ at hout
  change last.batches ≤ _ at hbLast
  change last.columns ≤ _ at hcLast
  change last.rowCount = _ at hrLast
  have sizeEq : run G (sizeRule d k) = ⟨p.size,z.batches,z.columns,z.rowCount⟩ := by
    simp only [sizeRule, run_bind, run, Nat.add_zero]
    rfl
  have witEq : run G (witnessRule d k) =
      ⟨last.out, z.batches + last.batches, z.columns + last.columns, z.rowCount + last.rowCount⟩ := by
    exact run_bind G _ _
  dsimp only
  rw [sizeEq, witEq]
  refine ⟨hout ▸ good.1, hout ▸ good.2, hb, Nat.add_le_add hb hbLast, hpaid, ?_⟩
  unfold paid
  simp only [hrLast, Nat.add_zero]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hcols hcLast))
    (Nat.mul_le_mul_left _ hrows)

#print axioms fixed_degree_upper
end Paper01.Graph.RegularEndToEnd

