import Z3Play

namespace Thin
open Batch2 BinaryReduction.FrontTwoBatch
variable {n M : ℕ} {s : ℝ}

inductive Walk (P : Param n M s) (A : Board n) (x : Match P) : ℕ → Match P → Prop where
  | start : Walk P A x 0 x
  | move {t : ℕ} {y : Match P} (r : Walk P A x t y) (d : Act n) :
      Walk P A x (t+1) (next P A y d)

#print axioms Walk
end Thin
