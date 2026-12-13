import Batch2Lot
import Batch2Policy

/-! A finite random table. A single pair of proposals works for every
possible current target, while a private correction is sampled for each. -/
namespace Batch2.Lot
open Finset
open scoped Classical
noncomputable section
variable {I H : Type} [Fintype I] [Fintype H] {p z : I → ℝ}

abbrev Mark (I : Type) := I × Bool

def α (p z : I → ℝ) (i : I) := min 1 (z i / chosen p z i)
def rem (p z : I → ℝ) (i : I) :=
  if rate p z = 0 then z i else delayed p z i / rate p z
def singleMark (p z : I → ℝ) (i : I) (o : Mark I) : ℝ :=
  if o.2 then (1-α p z i) * rem p z o.1 else if i=o.1 then α p z i else 0
def correction (p z : I → ℝ) (x : I × I) (o : Mark I) :=
  takeFirst p z x.1 x.2 * singleMark p z x.1 o +
    (1-takeFirst p z x.1 x.2) * singleMark p z x.2 o

theorem rem_prob (hp : Prob p) (hz : Prob z) : Prob (rem p z) := by
  by_cases e : rate p z = 0
  · rw [show rem p z = z by funext i;simp [rem,e]]
    exact hz
  have hn : 0 ≤ rate p z := sum_nonneg fun i _ => (flags hp hz i).2.1
  refine ⟨fun i => ?_,?_⟩
  · simp only [rem,if_neg e]
    exact div_nonneg (flags hp hz i).2.1 hn
  · simp only [rem,if_neg e,← sum_div]
    exact div_self e

theorem single_prob (hp : Prob p) (hz : Prob z) (i : I) : Prob (singleMark p z i) := by
  have lo : 0 ≤ α p z i := le_min zero_le_one (div_nonneg (hz.1 i) ((valid_choices hp z).1 i))
  have hi : 0 ≤ 1-α p z i := sub_nonneg.mpr (min_le_left _ _)
  constructor
  · intro o
    exact ite_nonneg (mul_nonneg hi ((rem_prob hp hz).1 _)) (ite_nonneg lo le_rfl)
  · rw [Fintype.sum_prod_type]
    simp [singleMark,sum_add_distrib,← mul_sum,(rem_prob hp hz).2]

theorem correction_prob (hp : Prob p) (hz : Prob z) (x : I × I) : Prob (correction p z x) := by
  constructor
  · intro o
    exact add_nonneg
      (mul_nonneg (take_valid hp z _ _).1 ((single_prob hp hz _).1 o))
      (mul_nonneg (sub_nonneg.mpr (take_valid hp z _ _).2) ((single_prob hp hz _).1 o))
  · simp [correction,sum_add_distrib,← mul_sum,fun i => (single_prob hp hz i).2]

def drafts (p : I → ℝ) := joint p (fun _ => p)
theorem drafts_prob (hp : Prob p) : Prob (drafts p) := joint_prob hp fun _ => hp

theorem select (hp : Prob p) (z : I → ℝ) (f : I → ℝ) :
    E (drafts p) (fun x => takeFirst p z x.1 x.2 * f x.1 + (1-takeFirst p z x.1 x.2)*f x.2)
      = E (chosen p z) f := by
  rw [E_add]
  simp only [E,drafts,joint,Fintype.sum_prod_type,← mul_assoc]
  rw [sum_comm (f:=fun i j => p i * p j * (1-takeFirst p z i j)*f j),← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by rw [← sum_mul,← sum_mul,← add_mul,two_drafts hp])

theorem residual_rem (hp : Prob p) (hz : Prob z) (i : I) :
    (∑ j, (chosen p z j-ordinary p z j)) * rem p z i = delayed p z i := by
  by_cases e : rate p z = 0
  · have id : ∑ j, (chosen p z j-ordinary p z j) = rate p z := by
      rw [sum_sub_distrib,(valid_choices hp z).2]
      have a := sum_congr (s₁:=univ) rfl (fun j _ => (flags hp hz j).2.2)
      rw [sum_add_distrib,hz.2] at a
      unfold rate;linarith
    rw [← residual hp hz i,id,e,zero_mul,zero_mul]
  · simpa only [rem,if_neg e] using residual hp hz i

theorem marginal (hp : Prob p) (hz : Prob z) (o : Mark I) :
    E (drafts p) (fun x => correction p z x o) = flag p z o.1 o.2 := by
  unfold correction
  rw [select hp z (fun i => singleMark p z i o)]
  rcases o with ⟨i,_|_⟩
  · simp [singleMark,E,mul_ite,flag,α,accept hp hz]
  · simp only [singleMark,E,flag,↓reduceIte,← mul_assoc,← sum_mul]
    simp only [mul_sub,mul_one,α,accept hp hz]
    exact residual_rem hp hz i

theorem correction_law (hp : Prob p) (hz : Prob z) (f : Mark I → ℝ) :
    E (drafts p) (fun x => E (correction p z x) f) =
    E (fun o : Mark I => flag p z o.1 o.2) f := by
  simp only [E,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  rw [← sum_mul,← marginal hp hz]
  rfl

theorem ordinary_mem {x : I × I} {o : Mark I}
    (e : 0 < correction p z x o) (ho : o.2 = false) :
    o.1 = x.1 ∨ o.1 = x.2 := by
  by_contra! bad
  simp [correction,singleMark,ho,bad.1.symm,bad.2.symm] at e

#print axioms correction_law
#print axioms ordinary_mem
end
end Batch2.Lot

