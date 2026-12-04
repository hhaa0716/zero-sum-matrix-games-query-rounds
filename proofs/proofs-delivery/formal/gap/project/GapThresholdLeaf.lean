import GapThresholdHistory
import GapExecCenterActual
import GapThresholdNoise
import GapExecCenterCut

/-! On a realized leaf, a cover of all first-batch stages and a bound on
the two empirical cut deviations imply the original transcript certificate. -/
noncomputable section
open scoped BigOperators
namespace Paper01.GapThresholdHistory
open GapExecProtocol FrontHistory FrontHistLocal GapExecCenter BinaryReduction.FrontTwoBatch
open Upper.IntervalSolver Upper.ZeroError GapNoiseCoupled
variable {n d l k H : ℕ} [NeZero n]
local notation "Rec" => Record n d l k

def rowCharge (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (hd : 0<d) (hb : ∀ j,0≤b j)
    (hk : 0<k) (A : Board n) (v e : ℝ) (r : List Rec) (a : Rec) :=
  let law := GapExecTree.laws (rule e) (GapExecSolver.strategies tier b hd hb) hk A v
  |GapNoise.score (treeX (GapExecTree.restore hk A) (v+e) (a::r)).val
    (rowError (mat A) law r a)|

def colCharge (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (hd : 0<d) (hb : ∀ j,0≤b j)
    (hk : 0<k) (A : Board n) (v e : ℝ) (r : List Rec) (a : Rec) :=
  let law := GapExecTree.laws (rule e) (GapExecSolver.strategies tier b hd hb) hk A v
  |GapNoise.score (treeY (GapExecTree.restore hk A) (v-e) (a::r)).val
    (colError (mat A) law r a)|

theorem leaf (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (hd : 0<d) (hb : ∀ j,0≤b j)
    (hk : 0<k) (A : Board n) (unit : ∀ i j, mat A i j ∈ Set.Icc 0 1)
    (v e δ B : ℝ) (hB : 0<B) (he : 0<e) (herr : 2*δ + 4*b 0*b (Fin.last H) ≤ e)
    (level : Fin (H+1) → ℝ) (hlev : ∀ j, 2 ≤ level j)
    (cover : List Rec → Rec → Prop)
    (represent : ∀ r a, cover r a →
      let hist := GapExecTree.restore (d:=d) (l:=l) hk A
      (∀ j, excess (treeX hist (v+e) r) (treeX hist (v+e) (a::r)) (level j) ≤ B/level j) →
      (∀ j, excess (treeY hist (v-e) r) (treeY hist (v-e) (a::r)) (level j) ≤ B/level j) →
      GapCut.Represents (GapExecSolver.stage tier b hd hb a.1 A unit)
        (treeX hist (v+e) (a::r)).val (treeY hist (v-e) (a::r)).val δ)
    (leaf : List Rec) (cov : GapThresholdCoverTree.allGood cover leaf)
    (small : GapNoiseTree.acc (rowCharge tier b hd hb hk A v e) leaf +
      GapNoiseTree.acc (colCharge tier b hd hb hk A v e) leaf +
      (2*e/B)*(2*Real.log (n:ℝ)) < leaf.length*e) :
    FrontGrid.Good (mat A) v e (FrontHistory.output (GapExecTree.restore hk A leaf) leaf.length v e) := by
  let hist := GapExecTree.restore (d:=d) (l:=l) hk A
  let S (t : Fin leaf.length) := GapExecSolver.stage tier b hd hb (edgeAt leaf t).2.1 A unit
  have hc (t : Fin leaf.length) := centers_at hk A (v+e) (v-e) leaf t
  apply center_certificate (hist leaf) unit (restore_observed hk A leaf) hB he herr S level hlev
  · intro t rx cy
    obtain ⟨x0,y0,x1,y1⟩ := hc t
    have hr := represent (edgeAt leaf t).1 (edgeAt leaf t).2 (all_edges leaf cov t)
    dsimp only at hr
    rw [x0,y0,x1,y1] at hr
    exact hr rx cy
  · let fr := rowCharge tier b hd hb hk A v e
    let fc := colCharge tier b hd hb hk A v e
    have eq (t : Fin leaf.length) :
        GapCut.noise (S t) (xCenter (hist leaf) (t.val+1) (v+e)).val
          ((hist leaf).xs t.val).val (yCenter (hist leaf) (t.val+1) (v-e)).val
          ((hist leaf).ys t.val).val =
          fr (edgeAt leaf t).1 (edgeAt leaf t).2 + fc (edgeAt leaf t).1 (edgeAt leaf t).2 := by
      obtain ⟨_,_,x1,y1⟩ := hc t
      obtain ⟨mx,my⟩ := moves_at hk A leaf t
      change treeX hist _ _ = _ at x1
      change treeY hist _ _ = _ at y1
      change (hist leaf).xs t.val = _ at mx
      change (hist leaf).ys t.val = _ at my
      rw [← x1, ← y1, mx,my]
      exact GapThresholdNoise.edge (rule e) tier b hd hb hk A unit v _ _ _ _
    simp_rw [eq]
    rw [Finset.sum_add_distrib,sum_edges,sum_edges]
    exact small

#print axioms leaf
end Paper01.GapThresholdHistory
