import GapThresholdProbability
import GapThresholdLeaf

namespace Paper01.GapThresholdOne
noncomputable section
open Finset FrontHistLocal FrontHistory GapExecProtocol GapExecCenter
open BinaryReduction.FrontTwoBatch GapThresholdCoverTree Upper
open scoped Classical
variable {n d l k H : ℕ} [NeZero n]
local notation "Rec" => Record n d l k

theorem single (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (hd : 0<d)
    (hb : ∀ j, 0≤b j) (hk : 0<k) (A : Board n)
    (unit : ∀ i j, mat A i j ∈ Set.Icc 0 1)
    (v e δ B : ℝ) (hB : 0<B) (he : 0<e) (herr : 2*δ + 4*b 0*b (Fin.last H) ≤ e)
    (level : Fin (H+1) → ℝ) (hlev : ∀ j, 2 ≤ level j)
    (T : ℕ) (hT : 0 < T) (time : 8*Real.log (n:ℝ) ≤ B*T)
    (lam α dc : ℝ) (hla : 0 < lam) (hα : 0 < α)
    (num : GapThresholdProbability.noiseCut n k T lam α ≤ lam*((T:ℝ)*e/4))
    (C : List Rec → Probe n d l → Prop)
    (cover : ∀ r, ∑ s, (GapExecTree.laws (rule e) (GapExecSolver.strategies tier b hd hb)
        hk A v r).first s * miss (C r s) ≤ dc)
    (represent : ∀ (r : List Rec) (a : Rec), C r a.1 →
      let hist := GapExecTree.restore (d:=d) (l:=l) hk A
      (∀ j, excess (treeX hist (v+e) r) (treeX hist (v+e) (a::r)) (level j) ≤ B/level j) →
      (∀ j, excess (treeY hist (v-e) r) (treeY hist (v-e) (a::r)) (level j) ≤ B/level j) →
      GapCut.Represents (GapExecSolver.stage tier b hd hb a.1 A unit)
        (treeX hist (v+e) (a::r)).val (treeY hist (v-e) (a::r)).val δ) :
    let L := GapExecSolver.strategies tier b hd hb
    1 - ((T:ℝ)*dc + (α+α)) ≤ VaryingTree.probability (weight (rule e) L A v) (step hk A)
      (fun h => FrontGrid.Good (mat A) v e (output h T v e)) T 0 (empty n) := by
  apply GapThresholdProbability.single hk A unit _ v e T lam α dc hla hα C cover num
  intro r hr cov small
  have tR : (0 : ℝ) < T := by exact_mod_cast hT
  have scale : (2*e/B)*(2*Real.log (n:ℝ)) ≤ (T:ℝ)*e/2 := by
    have ident : (2*e/B)*(2*Real.log (n:ℝ)) =
        (e/(2*B))*(8*Real.log (n:ℝ)) := by field_simp; ring
    rw [ident]
    calc
      _ ≤ (e/(2*B))*(B*T) := mul_le_mul_of_nonneg_left time (by positivity)
      _ = _ := by field_simp
  have total := GapThresholdHistory.leaf tier b hd hb hk A unit v e δ B hB he herr level hlev
    (fun p a => C p a.1) represent r cov
  rw [hr] at total
  apply total
  change GapThresholdProbability.noiseSum hk A (GapExecSolver.strategies tier b hd hb) v e r +
    (2*e/B)*(2*Real.log (n:ℝ)) < (T:ℝ)*e
  linarith [mul_pos tR he]

#print axioms single
end
end Paper01.GapThresholdOne
