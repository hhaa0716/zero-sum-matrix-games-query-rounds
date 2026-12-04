import PairBase
import PairScale
import NoiseConcentration

/-! Lift a conditional background failure bound over every independent choice
of row and column permutations.  The resulting count concerns the same
unconditioned finite worlds used by the query lower bound. -/
namespace Paper01.Full201.Noise

open Finset
open scoped Classical
noncomputable section

private theorem label_rows {n g : ℕ} (a : PairBase.Labels n) (hg : g ≤ n) :
    (PairBase.G g a).card = g := by
  let e : ↥(PairBase.G g a) ≃ Fin g :=
    { toFun := fun i => ⟨(a.2.symm i.val).val, (PairBase.mem_low a.2 g i.val).mp i.property⟩
      invFun := fun i => ⟨a.2 ⟨i.val, i.isLt.trans_le hg⟩,
        (PairBase.mem_low a.2 g _).mpr (by simp)⟩
      left_inv := fun i => Subtype.ext (a.2.apply_symm_apply i.val)
      right_inv := fun i => Fin.ext (by simp) }
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e

private theorem aggregate_bad {n d g : ℕ} [NeZero d] {β : ℝ}
    (conditional : ∀ a : PairBase.Labels n,
      ((univ.filter (fun z : PairBase.Noise n d => ¬ PairBase.goodBackground g (a,z))).card : ℝ)
        ≤ β * Fintype.card (PairBase.Noise n d)) :
    ((univ.filter (fun w : PairBase.World n d => ¬ PairBase.goodBackground g w)).card : ℝ)
      ≤ β * Fintype.card (PairBase.World n d) := by
  have h : (univ.filter (fun w : PairBase.World n d => ¬ PairBase.goodBackground g w)).card
      = ∑ a : PairBase.Labels n, (univ.filter (fun z : PairBase.Noise n d =>
        ¬ PairBase.goodBackground g (a,z))).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [h, Nat.cast_sum]
  calc
    _ ≤ ∑ _a : PairBase.Labels n, β * Fintype.card (PairBase.Noise n d) :=
      sum_le_sum fun a _ => conditional a
    _ = _ := by
      change _ = β * (Fintype.card (PairBase.Labels n × PairBase.Noise n d) : ℝ)
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      ring

private theorem deficient_iff {n d g : ℕ} [NeZero d] (hg : g ≤ n)
    (a : PairBase.Labels n) (z : PairBase.Noise n d) :
    ¬ PairBase.goodBackground g (a,z) ↔ ∃ j : Fin n,
      (((PairBase.G g a).filter (fun i => (z (i,j)).val = 0)).card : ℝ) <
        ((PairBase.G g a).card : ℝ) / (2 * (d:ℝ)) := by
  have hits (i j : Fin n) : PairBase.hit z (i,j) ↔ (z (i,j)).val = 0 :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  simp only [PairBase.goodBackground, hits, label_rows a hg, not_forall, not_le]

private theorem rate_weaken {n d g : ℕ} (hd : 4 ≤ d) :
    (n : ℝ)*Real.exp (-(g:ℝ)/(8*(d:ℝ))) ≤
      (n : ℝ)*Real.exp (-(g:ℝ)/(2*(d:ℝ)^2)) := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  apply Real.exp_le_exp.mpr
  have hp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg g) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr h4) hp.le]

/-- Number of unconditioned worlds failing the background density requirement. -/
theorem bad_density {n d g : ℕ} [NeZero d] (hg : g ≤ n) :
    ((univ.filter (fun w : PairBase.World n d => ¬ PairBase.goodBackground g w)).card : ℝ)
      ≤ (n:ℝ)*Real.exp (-(g:ℝ)/(8*(d:ℝ))) * Fintype.card (PairBase.World n d) := by
  apply aggregate_bad
  intro a
  have eq' : univ.filter (fun z : PairBase.Noise n d => ¬ PairBase.goodBackground g (a,z))
      = deficient (PairBase.G g a) d := by
    ext z
    simp only [deficient, mem_filter, mem_univ, true_and, hitRows]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (deficient_iff hg a z).mp h⟩,
      fun h => (deficient_iff hg a z).mpr (mem_filter.mp h).2⟩
  rw [eq', mul_comm]
  simpa only [label_rows a hg] using deficient_card (PairBase.G g a) d

/-- A common denominator with the chosen cofinal schedule. -/
theorem bad_density_hoeffding {n d g : ℕ} [NeZero d] (hg : g ≤ n) (hd : 4 ≤ d) :
    ((univ.filter (fun w : PairBase.World n d => ¬ PairBase.goodBackground g w)).card : ℝ)
      ≤ (n:ℝ)*Real.exp (-(g:ℝ)/(2*(d:ℝ)^2)) * Fintype.card (PairBase.World n d) :=
  (bad_density hg).trans (mul_le_mul_of_nonneg_right (rate_weaken hd) (Nat.cast_nonneg _))

theorem bad_density_scaled {N : ℕ} (hN : 2 ≤ N) [NeZero (PairScale.d N)] :
    ((univ.filter (fun w : PairBase.World (PairScale.n N) (PairScale.d N) =>
      ¬ PairBase.goodBackground (PairScale.g N) w)).card : ℝ) ≤
      (N:ℝ)^4950 * Real.exp (-(N:ℝ)^198 / 2) *
        Fintype.card (PairBase.World (PairScale.n N) (PairScale.d N)) := by
  have hh := PairScale.parameters hN
  have hd : 4 ≤ PairScale.d N := calc
    4 = (2:ℕ)^2 := by decide
    _ ≤ N^2 := Nat.pow_le_pow_left hN 2
    _ ≤ N^297 := pow_le_pow_right' (by omega) (by decide)
  have density := bad_density_hoeffding (hh.2.2.1.trans hh.2.2.2.1) hd
  have ee : -(PairScale.g N:ℝ)/(2*(PairScale.d N:ℝ)^2) =
      -(N:ℝ)^198/2 := by
    rw [← PairScale.density_ratio hN]
    ring
  simpa only [ee, PairScale.n, Nat.cast_pow] using density

#print axioms bad_density
#print axioms bad_density_scaled

end
end Paper01.Full201.Noise
