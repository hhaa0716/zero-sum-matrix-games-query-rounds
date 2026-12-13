import M5Formula
import Q5Bounds
import Edge2BoundaryOptimum

namespace Review.Stair
open Edge2.Coarse.Stair

theorem available : HybridRate := by
  intro d p hd hd1 hp hp1 j hj
  exact lemma12 hd hd1 hp hp1 hj

theorem theorem14 {L : ℕ} (hL : 0<L) {s : ℝ} (hs : 1-1/(L:ℝ)<s) :
    Upper s (L+1) := openCell available hL hs

theorem theorem14_boundary {L : ℕ} (hL : 2≤L) :
    Upper (1-1/(L:ℝ)) L := stepPoint available hL

#print axioms theorem14
#print axioms theorem14_boundary
#print axioms Edge2.Coarse.Stair.staircase
#print axioms Edge2.Coarse.Stair.Boundary.critical
end Review.Stair
