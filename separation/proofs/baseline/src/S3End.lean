import S3Truncate

/-! The selected strategy is paid for on the original raw matrix.
All input-grid rounding is local to observed entries, and repeated
entries are removed by the certified cache compiler. -/
namespace Thin
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open BinaryReduction.WholeWindow MeasureTheory Bandit Batch2 Complexity
open scoped Classical
noncomputable section
variable {n J M : ℕ} [NeZero n] {Q ε : ℝ}
variable (c : Script n J M)

def Script.query (Q : ℝ) : Rule (Cell n) ℚ :=
  queryRule (fun _ => True) (cached (c.plan Q))

def Script.read (Q : ℝ) (tr : Transcript (Cell n) ℚ) : Answer n :=
  readOutput (c.answer Q (fun _ => 0)) (fun _ => True) (cached (c.plan Q)) (c.answer Q) M tr

omit [NeZero n] in
theorem Script.hard (hQ : 0 < Q) (A : Raw n) :
    let tr := run (c.query Q) (fun _ => A) M
    (addresses tr).card = queryCount tr ∧ (queryCount tr:ℝ) ≤ Q ∧
      c.read Q tr = c.answer Q A := by
  have ca := c.causal Q
  have cc := cached_causal ca
  refine ⟨Unified.distinct ca A trivial,?_,compiled_output cc A trivial _⟩
  unfold Script.query
  rw [compiled_cost cc A trivial]
  exact (Nat.cast_le.mpr (Finset.sum_le_sum (fun j _ =>
    cached_batch_le (c.plan Q) A j))).trans (c.cap Q hQ.le A M).1

theorem Script.win (hQ : 0 < Q) (hJ : 0 < J) (hsize : 2*(1/J:ℝ) ≤ ε)
    (A : Raw n) (hA : ∀ i, A i ∈ Set.Icc (0:ℚ) 1) (hit : c.hit Q ε (grid J A)) :
    Batch2.success (2*ε) A (c.read Q (run (c.query Q) (fun _ => A) M)) := by
  rw [(c.hard hQ A).2.2,Script.answer,if_pos hit.1]
  exact Batch2.transfer hit.2.1 (approx hJ hA)
    ((add_le_add hit.2.2 hsize).trans (by linarith))

set_option maxHeartbeats 650000 in
theorem Protocol.fixedGrid {S V D : Type} (P : Protocol n S V D M Q ε)
    (hQ : 0 < Q) (hJ : 0 < J) (hsize : 2*(1/J:ℝ) ≤ ε) (kind : InputClass) :
    Complexity.Exact n kind (2*ε) M Q := by
  obtain ⟨q,hq,risk⟩ := P.common hJ
  let Ω := Profile n J M Q ε
  let meas : MeasurableSpace Ω := ⊤
  let sg : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let ask := fun g : Ω => (realize g).query Q
  let out := fun (g : Ω) tr => pack .both ((realize g).read Q tr)
  refine ⟨Ω,inferInstance,meas,(coins hq).toMeasure,inferInstance,sg,ask,out,?_⟩
  intro A hA
  let L : Raw n := fun i => A i.1 i.2
  refine ⟨fun g => ⟨((realize g).hard hQ L).1,((realize g).hard hQ L).2.1⟩,?_⟩
  have e := lt_of_le_of_lt (risk (grid J L)) (by norm_num : (1:ℝ)/8 < 1/4)
  apply Complexity.chance3 hq _ _ e
  · intro g bad
    unfold Script.bad
    split
    · rename_i good
      have pair := (realize g).win hQ hJ hsize L (fun i => allowed_bounded hA _ _) good
      exact False.elim (bad (packGood .both A _ pair))
    · rfl
  · intro g;unfold Script.bad;split <;> norm_num

theorem Protocol.solve {S V D : Type} (P : Protocol n S V D M Q ε)
    (hQ : 0<Q) (he : 0<ε) (kind : InputClass) :
    Complexity.Exact n kind (2*ε) M Q := by
  obtain ⟨J,h⟩ := exists_nat_gt (2/ε)
  have pos : 0 < (J:ℝ) := lt_trans (by positivity) h
  have hJ : 0 < J := Nat.cast_pos.mp pos
  apply P.fixedGrid hQ hJ _ kind
  rw [← mul_div_assoc,div_le_iff₀ pos]
  linarith [(div_lt_iff₀ he).mp h]

#print axioms Script.hard
#print axioms Script.win
#print axioms Protocol.fixedGrid
#print axioms Protocol.solve
end
end Thin
