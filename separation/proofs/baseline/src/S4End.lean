import S4Chain
import S4Finish

namespace Thin
open Batch2 BinaryReduction.WholeWindow
noncomputable section
variable {n M B : ℕ} [NeZero n] {s : ℝ} {P : Param n M s}

theorem Block.full (H : Block P B) (hB : 0 < B) :
    FullTree P ⌈(M:ℝ)/B⌉₊ := by
  intro J hJ p hp
  have cover : M ≤ ⌈(M:ℝ)/B⌉₊*B := by
    have low := (div_le_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr hB)).mp (Nat.le_ceil ((M:ℝ)/B))
    exact_mod_cast low
  obtain ⟨q,x,ca,obs,r,c,e⟩ := H.many hJ hp _ M le_rfl cover
  refine ⟨q,ca,x,obs,r,?_,?_⟩
  · intro a ha
    have old := c a ha
    rw [div_self P.mp.ne'] at old
    linarith only [old,((r a).terminal hJ).2 ha |>.1]
  have mp := P.mp
  have eq : (M:ℝ)/(32*M) = 1/32 := by field_simp
  linarith only [e,eq]

theorem Block.solve (H : Block P B) (hB : 0 < B) (kind : InputClass) :
    Complexity.Exact n kind s (3*⌈(M:ℝ)/B⌉₊) (4*charge P) :=
  (H.full hB).solve kind

#print axioms Block.full
#print axioms Block.solve
end
end Thin
