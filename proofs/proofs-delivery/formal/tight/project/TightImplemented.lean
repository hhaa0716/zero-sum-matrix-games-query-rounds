import TightState
import TightOuter
import TightMWReadout

/-! The query rule fixes a tape and the numerical parameters before it sees
the matrix. Its state stores the public trajectory and the two arrays of
integer gains accumulated from the returned lines. -/
namespace Paper01.TightImplemented
noncomputable section
open TightMW TightState TightOuter
open scoped Classical
variable {n : ℕ} [NeZero n]

def kernel (n : ℕ) [NeZero n] (η : ℝ) (he : 0≤η) (k d : ℕ)
    (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) :
    TightCross.Kernel n (k*d) k (S n) (Hist n) where
  initial := start n
  candidates b s := TightBlock.candidates (norm η he s.rowCount) (norm η he s.colCount) (chunk k u b)
  select b s := TightBlock.selectFromRect η he (norm η he s.rowCount) (norm η he s.colCount) (chunk k u b)
  chosen _ _ h := TightState.chosen k h
  update _ s h := TightState.update s h

theorem next_fromHist (A : BinaryReduction.FrontTwoBatch.Board n) (η : ℝ) (he : 0≤η) (k d : ℕ)
    (hd : 0<d) (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) (b : ℕ) (g : Hist n) :
    TightCross.next (kernel n η he k d u) A b (fromHist (TightBlock.bitBoard A) g) =
      fromHist (TightBlock.bitBoard A)
        (TightBlock.block (TightBlock.bitBoard A) η he
          (TightWeights.rowDist (TightBlock.bitBoard A) he g)
          (TightWeights.colDist (TightBlock.bitBoard A) he g) (chunk k u b) ++g) := by
  let p := TightWeights.rowDist (TightBlock.bitBoard A) he g
  let q := TightWeights.colDist (TightBlock.bitBoard A) he g
  let z := chunk k u b
  let s := fromHist (TightBlock.bitBoard A) g
  let h := TightBlock.selectFromRect η he p q z (TightCross.rect A (TightBlock.candidates p q z))
  change update s h (TightCross.rowLines A (chosen k h)) (TightCross.colLines A (chosen k h)) = _
  dsimp only [h]
  rw [TightBlock.selectFromRect_actual A η he p q z hd]
  exact update_lines A g _ (TightBlock.block_length _ η he p q z)

theorem states_fromHist (A : BinaryReduction.FrontTwoBatch.Board n) (η : ℝ) (he : 0≤η) (k d : ℕ)
    (hd : 0<d) (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) (B : ℕ) :
    TightCross.states (kernel n η he k d u) A B =
      fromHist (TightBlock.bitBoard A) (outer (TightBlock.bitBoard A) η he k d u B) := by
  induction B with
  | zero => rfl
  | succ b ih =>
    rw [TightCross.states, ih]
    exact next_fromHist A η he k d hd u b _

theorem actual (A : BinaryReduction.FrontTwoBatch.Board n) (η : ℝ) (he : 0≤η) (k d : ℕ)
    (hd : 0<d) (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) (B : ℕ) :
    let K := kernel n η he k d u
    let tr := Adaptive.run (TightCross.rule K) (fun _ => A) (2*B)
    tr.length = 2*B ∧ Adaptive.queryCount tr ≤ min (n^2) (B*((k*d)*(k*d)+2*n*k)) ∧
      TightCross.readout K B tr =
        fromHist (TightBlock.bitBoard A) (outer (TightBlock.bitBoard A) η he k d u B) := by
  simpa only [states_fromHist A η he k d hd u B] using TightCross.actual (kernel n η he k d u) A B

/-- The public terminal decoder reads only the two gain arrays and committed
moves. The zero-length value is defined to make the rule total. -/
def report (s : S n) : ℝ × (TightPool.Dist n × TightPool.Dist n) :=
  (TightMWReadout.midpoint s.hist.length (Finset.univ.sup s.rowCount) (Finset.univ.sup s.colCount),
    if ht : 0<s.hist.length then (TightMWReadout.rowMix s.hist ht,TightMWReadout.colMix s.hist ht)
      else (norm 0 le_rfl 0,norm 0 le_rfl 0))

theorem report_fromHist (A : TightMW.Board n) (g : Hist n) (hg : 0<g.length) :
    report (fromHist A g) =
      (TightMWReadout.midpoint g.length (TightMWReadout.rowMax A g) (TightMWReadout.colMax A g),
        TightMWReadout.rowMix g hg,TightMWReadout.colMix g hg) := by
  apply Prod.ext
  · rfl
  · change (dite (0<g.length) (fun ht => (TightMWReadout.rowMix g ht, TightMWReadout.colMix g ht))
      (fun _ => (norm 0 le_rfl 0, norm 0 le_rfl 0))) = _
    exact dif_pos hg

#print axioms actual
end
end Paper01.TightImplemented



