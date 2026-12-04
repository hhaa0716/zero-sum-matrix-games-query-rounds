import GapMaskLocalValueMain

/-! For each possible hidden row the strong board has a known, exact
best-response gap for any candidate pair of local strategies. -/
namespace Paper01.GapMaskLocalValueGap
open GapMaskLocalValueMain GapMaskLocalValueBoard GapCutLocal GapMaskProbe
open Finset BinaryReduction.FrontTwoBatch FrontHistLocal Upper.DenseTransfer FrontBlind
open scoped Classical
noncomputable section
variable {n H : ℕ}

theorem pay_formula (S : Set (Fin n)) (i : Fin n) {p q : Fin n → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    pay (mat (strong S i)) p q = 1 - FrontCover.outside q S * (1-p i) := by
  have linear (c : Fin n) : dot p (fun r => mat (strong S i) r c) =
      if c ∈ S then 1 else p i := by
    by_cases hc : c ∈ S
    · simp [dot,mat,strong,hc,hp.2]
    · have eval (r : Fin n) : mat (strong S i) r c = if r = i then 1 else 0 := by
        by_cases hr : r = i <;> simp [mat,strong,hc,hr]
      simp [dot,eval,hc,mul_ite]
  change dot p (fun r => dot q (mat (strong S i) r)) = _
  rw [← dot_swap]
  simp_rw [linear]
  unfold dot
  have atc (j : Fin n) : q j * (if j ∈ S then 1 else p i) =
      q j - (if j ∉ S then q j else 0) * (1-p i) := by
    by_cases h : j ∈ S <;> simp [h]
    ring
  simp_rw [atc]
  rw [sum_sub_distrib,← sum_mul,hq.2,FrontCover.outside,sum_filter]

def gapAtMost (L : Layout n H) (A : Board n) (p q : Fin n → ℝ) (η : ℝ) : Prop :=
  ∀ u ∈ poly L.P L.b, ∀ v ∈ poly L.Q L.b, pay (mat A) u q - pay (mat A) p v ≤ η

/-- This iff gives the attained full restricted saddle gap. -/
theorem exact_gap (L : Layout n H) {i : Fin n} (hi : i ∈ L.P 0)
    {j : Fin n} (hj : j ∉ L.Q (Fin.last H)) {p q : Fin n → ℝ}
    (hp : p ∈ poly L.P L.b) (hq : q ∈ poly L.Q L.b) (η : ℝ) :
    gapAtMost L (strong (L.Q (Fin.last H)) i) p q η ↔ beta L*(1-p i) ≤ η := by
  let S := L.Q (Fin.last H)
  have one {w : Fin n → ℝ} (hw : w ∈ stdSimplex ℝ (Fin n)) : w i ≤ 1 := by
    rw [← hw.2]
    exact single_le_sum (fun k _ => hw.1 k) (mem_univ i)
  obtain ⟨j0,hj0⟩ := L.colNonempty
  have orig : j0 ∈ S := L.monQ (Fin.zero_le (Fin.last H)) hj0
  have pure := blend_mem L.monP hi i (t:=0) (by norm_num) (by norm_num)
    (fun k => L.betaNonneg.trans (L.betaLeast k))
  have mix := blend_mem L.monQ hj0 j L.betaNonneg L.betaLeOne L.betaLeast
  constructor
  · intro cert
    have cand := cert _ pure _ mix
    rw [pay_formula _ _ pure.1 hq.1,pay_formula _ _ hp.1 mix.1] at cand
    have wh : FrontCover.outside (blend j0 j (beta L)) S = beta L := by
      have outj : j ∉ S := hj
      let T := univ.filter (fun k => k ∉ S)
      have a : (∑ k ∈ T, atom j0 (1-beta L) k) = 0 := by
        apply sum_eq_zero
        intro k hk
        have ne : k ≠ j0 := fun h => (mem_filter.mp hk).2 (h ▸ orig)
        simp [atom,ne]
      have t : (∑ k ∈ T, atom j (beta L) k) = beta L := by
        rw [sum_eq_single j]
        · simp [atom]
        · intro k _ hk
          simp [atom,hk]
        · intro hm
          exact (hm (mem_filter.mpr ⟨mem_univ _,outj⟩)).elim
      change (∑ k ∈ T, (atom j0 (1-beta L) k + atom j (beta L) k)) = beta L
      rw [sum_add_distrib,a,t,zero_add]
    change _ - (1 - FrontCover.outside (blend j0 j (beta L)) S * (1-p i)) ≤ η at cand
    rw [wh] at cand
    simpa [blend,atom] using cand
  · intro h u hu v hv
    rw [pay_formula _ _ hu.1 hq.1,pay_formula _ _ hp.1 hv.1]
    have hn : 0 ≤ FrontCover.outside q S := sum_nonneg (fun k _ => hq.1.1 k)
    have lu := mul_nonneg hn (sub_nonneg.mpr (one hu.1))
    have le := mul_le_mul_of_nonneg_right (hv.2 (Fin.last H)) (sub_nonneg.mpr (one hp.1))
    change _ ≤ η
    dsimp [S,beta] at *
    linarith

#print axioms exact_gap
end
end Paper01.GapMaskLocalValueGap
