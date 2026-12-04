import GapEndUniform
import GapEndSelect
import GapEndProposal

namespace Paper01.GapEndUniform
open MeasureTheory TightPool GapEndSelect GapEnd
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} [NeZero n]

def toSeed (z : Raw) : Seed := ⟨z.1,z.2.1,z.2.2⟩

def propose (A : Board n) (t : ℝ) (anchor extra : Hist n) (z : Raw) :
    Option (Fin n × Fin n) :=
  draw (rowDist t (rowScore A anchor)) (fun i => gate t (rowScore A extra i))
    (colDist t (colScore A (extra ++ anchor))) z

theorem propose_atom (A : Board n) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (anchor extra : Hist n) (o : Option (Fin n × Fin n)) :
    MeasurableSet {z | propose A t anchor extra z = o} ∧
    rawLaw.real {z | propose A t anchor extra z = o} = GapEndProposal.mass A t anchor extra o := by
  have hg (i : Fin n) : (gate t (rowScore A extra i)).val = w A t extra i := by
    apply gate_val ht ht'
    induction extra with
    | nil => simp [rowScore]
    | cons ij tail ih =>
      simpa only [rowScore,List.map_cons,List.sum_cons] using add_nonneg (hA i ij.2) ih
  have h := atom (rowDist t (rowScore A anchor)) (fun i => gate t (rowScore A extra i))
    (colDist t (colScore A (extra ++ anchor))) o
  refine ⟨h.1,h.2.trans ?_⟩
  cases o with
  | none => simp only [weight,successRate,rowDist_val,hg,GapEndProposal.mass,GapEndProposal.rate_sum]
  | some ij => simp only [weight,GapEndProposal.mass,rowDist_val,colDist_val,hg]

#print axioms propose_atom
end
end Paper01.GapEndUniform
