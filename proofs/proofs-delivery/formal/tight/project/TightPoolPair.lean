import TightPoolLaw
import TightBlock

/-! Accepted pairs from the same implementation used to select actions in
the prepaid rectangle. Unsuccessful pools use the algorithm's fallback,
so their contribution only increases the appropriate atom masses. -/
namespace Paper01.TightPool
open MeasureTheory TightBlock
open scoped Classical BigOperators
noncomputable section
variable {n d : ℕ} [NeZero n]

private theorem fallback_meas (p : Dist n) :
    Measurable (fun z : Seeds d => if hd : 0<d then label p (z ⟨0,hd⟩) else 0) := by
  by_cases hd : 0 < d
  · simp only [dif_pos hd, label]
    exact ((one_meas p).comp measurable_fst).comp (measurable_pi_apply _)
  · simp only [dif_neg hd]
    exact measurable_const

theorem pick_meas (p : Dist n) (a : Fin n → unitInterval) (i : Fin n) :
    MeasurableSet {z : Seeds d | pick p a z = i} := by
  let fallback (z : Seeds d) := if hd : 0 < d then label p (z ⟨0,hd⟩) else 0
  have eq : {z : Seeds d | pick p a z = i} =
    {z | first p a d z = some i} ∪ ({z | first p a d z = none} ∩ {z | fallback z = i}) := by
      ext z
      cases hs : first p a d z <;> simp [pick, hs, fallback]
  rw [eq]
  exact (first_meas p a d (.some i)).union ((first_meas p a d none).inter
    (fallback_meas p (measurableSet_singleton i)))

theorem pick_atom_lower (p : Dist n) (a : Fin n → unitInterval) (i : Fin n)
    (hz : 0 < successRate p a) :
    (1-(1-successRate p a)^d) * (p.val i*(a i).val/successRate p a) ≤
      (law d).real {z | pick p a z = i} := by
  rw [← first_some p a d i hz]
  apply measureReal_mono
  · intro z hz'
    change first p a d z = some i at hz'
    simp [pick,hz']
  · exact measure_ne_top _ _

theorem pair_atom (p q : Dist n) (a b : Fin n → unitInterval) (i j : Fin n)
    (e : ℝ) (he : e ≤ 1) (hp : 0 < successRate p a) (hq : 0 < successRate q b)
    (fp : (1-successRate p a)^d ≤ e) (fq : (1-successRate q b)^d ≤ e) :
    let event := {z : Seeds d × Seeds d | (pick p a z.1, pick q b z.2) = (i,j)}
    MeasurableSet event ∧
      (1-e)^2 * ((p.val i*(a i).val/successRate p a) *
        (q.val j*(b j).val/successRate q b)) ≤ ((law d).prod (law d)).real event := by
  dsimp only
  have hx : {z : Seeds d × Seeds d | (pick p a z.1, pick q b z.2) = (i,j)} =
      {z : Seeds d | pick p a z = i} ×ˢ {z : Seeds d | pick q b z = j} := by
    ext z
    simp [Prod.ext_iff]
  rw [hx]
  refine ⟨(pick_meas p a i).prod (pick_meas q b j), ?_⟩
  rw [measureReal_prod_prod]
  have base1 : 0 ≤ p.val i*(a i).val/successRate p a :=
    div_nonneg (mul_nonneg (p.property.1 i) (a i).property.1) hp.le
  have base2 : 0 ≤ q.val j*(b j).val/successRate q b :=
    div_nonneg (mul_nonneg (q.property.1 j) (b j).property.1) hq.le
  have h1 := (mul_le_mul_of_nonneg_right (sub_le_sub_left fp 1) base1).trans
    (pick_atom_lower p a i hp)
  have h2 := (mul_le_mul_of_nonneg_right (sub_le_sub_left fq 1) base2).trans
    (pick_atom_lower q b j hq)
  calc
    _ = ((1-e)*(p.val i*(a i).val/successRate p a)) *
        ((1-e)*(q.val j*(b j).val/successRate q b)) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg (by linarith) base2) measureReal_nonneg

#print axioms pair_atom
end
end Paper01.TightPool

