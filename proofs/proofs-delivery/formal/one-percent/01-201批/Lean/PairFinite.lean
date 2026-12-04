import PairHardRisk
import PairDeterministic

/-! Deterministic finite success bounds with the collision estimate
discharged on the full, common law of the 99-layer binary pair. -/
namespace Paper01.PairFinite
open PairScale BinaryReduction

theorem certificates {N R B : ℕ} (hN : 2≤N) (hR : R≤200) :
    PairEnvelope.Certificates N R B hN := by
  let : NeZero (n N) := ⟨(PairEnvelope.dim_pos hN).ne'⟩
  let : NeZero (d N) := ⟨(PairScale.parameters hN).1.ne'⟩
  apply PairDeterministic.certificates N R B hN hR
  intro ask
  exact PairCoupled.bad_cap hN ask B

#print axioms certificates
end Paper01.PairFinite
