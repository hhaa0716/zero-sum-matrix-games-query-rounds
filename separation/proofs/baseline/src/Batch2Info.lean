import GameAlternative
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Finite entropy calculus for the batching argument. All divergences below
are used only with the support hypothesis. The elementary Hellinger bound
suffices both for L1 control and for the clipped proposal residual. -/
namespace Batch2
open Finset Real
noncomputable section
variable {I : Type} [Fintype I] {p z : I → ℝ}

abbrev Prob (p : I → ℝ) := p ∈ stdSimplex ℝ I
def AC (z p : I → ℝ) := ∀ i, p i = 0 → z i = 0
def atom (x y : ℝ) := x*(log x - log y) - x + y
def kl (z p : I → ℝ) := ∑ i, atom (z i) (p i)
def ent (p : I → ℝ) := ∑ i, p i * log (p i)
def dist (z p : I → ℝ) := ∑ i, |z i - p i|

theorem hell {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : y=0 → x=0) :
    (√x - √y)^2 ≤ atom x y := by
  rcases hx.eq_or_lt with e | hx
  · subst x
    simp [atom,Real.sq_sqrt hy]
  have hy' := hy.lt_of_ne (fun e => hx.ne (hc e.symm).symm)
  have sx := Real.sqrt_pos.mpr hx
  have sy := Real.sqrt_pos.mpr hy'
  have h := Real.log_le_sub_one_of_pos (div_pos sy sx)
  rw [Real.log_div sy.ne' sx.ne', Real.log_sqrt hy, Real.log_sqrt hx.le] at h
  have aux : x * (√y / √x) = √x * √y := by
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  have hh := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x, mul_sub x, aux] at hh
  unfold atom
  nlinarith [Real.sq_sqrt hx.le,Real.sq_sqrt hy]

theorem atom_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : y=0 → x=0) :
    0 ≤ atom x y := (sq_nonneg _).trans (hell hx hy hc)

theorem kl_nn (hz : Prob z) (hp : Prob p) (hc : AC z p) : 0 ≤ kl z p :=
  sum_nonneg fun i _ => atom_nn (hz.1 i) (hp.1 i) (hc i)

theorem dist_sq (hz : Prob z) (hp : Prob p) (hc : AC z p) :
    (dist z p)^2 ≤ 4 * kl z p := by
  let u (i : I) := |√(z i) - √(p i)|
  let v (i : I) := √(z i) + √(p i)
  have eq : dist z p = ∑ i, u i * v i := by
    apply sum_congr rfl
    intro i _
    have ev : 0 ≤ v i := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    rw [← abs_of_nonneg ev]
    unfold u v
    rw [← abs_mul,show (√(z i) - √(p i)) * (√(z i) + √(p i)) = (√(z i))^2 - (√(p i))^2 by ring,
      Real.sq_sqrt (hz.1 i),Real.sq_sqrt (hp.1 i)]
  have hu : ∑ i, (u i)^2 ≤ kl z p := by
    apply sum_le_sum
    intro i _
    unfold u
    rw [sq_abs]
    exact hell (hz.1 i) (hp.1 i) (hc i)
  have hv : ∑ i, (v i)^2 ≤ 4 := by
    calc
      _ ≤ ∑ i, 2*(z i+p i) := by
        apply sum_le_sum
        intro i _
        unfold v
        nlinarith [sq_nonneg (√(z i)-√(p i)),Real.sq_sqrt (hz.1 i),Real.sq_sqrt (hp.1 i)]
      _ = _ := by rw [←mul_sum,sum_add_distrib,hz.2,hp.2];norm_num
  rw [eq,mul_comm 4]
  exact (sum_mul_sq_le_sq_mul_sq univ u v).trans
    (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (kl_nn hz hp hc))

theorem kl_eq (hz : Prob z) (hp : Prob p) :
    kl z p = ent z - ∑ i, z i * log (p i) := by
  simp only [kl,atom,mul_sub,sum_add_distrib,sum_sub_distrib,hz.2,hp.2,ent]
  ring

theorem ent_le (hp : Prob p) : ent p ≤ 0 := by
  apply sum_nonpos
  intro i _
  have hi : p i ≤ 1 := (single_le_sum (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2
  exact mul_nonpos_of_nonneg_of_nonpos (hp.1 i) (Real.log_nonpos (hp.1 i) hi)

theorem ent_ge [Nonempty I] (hp : Prob p) :
    -log (Fintype.card I) ≤ ent p := by
  let q := fun _ : I => (Fintype.card I : ℝ)⁻¹
  have hq : Prob q := by
    refine ⟨fun _ => by unfold q;positivity,?_⟩
    simp [q, Fintype.card_ne_zero]
  have hk := kl_nn hp hq (fun i hi => False.elim ((by unfold q; positivity : 0 < q i).ne' hi))
  rw [kl_eq hp hq] at hk
  simp only [q,← Finset.sum_mul,hp.2,one_mul,Real.log_inv] at hk
  exact sub_nonneg.mp hk

#print axioms hell
#print axioms dist_sq
#print axioms ent_ge
end
end Batch2

