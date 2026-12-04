import IntervalSolver

/-! Deterministic bounds for one opponent selected before the validation draw.
The empirical tail is formed conditionally on leaving the observed rectangle.
The displayed estimate is valid even when that event has zero probability. -/
namespace Paper01.GapCertGap
open Finset Upper.IntervalSolver
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tailMass (J : Finset ι) (q : Mix ι) : ℝ := ∑ j ∈ Jᶜ, q.val j

theorem tail_nonneg (J : Finset ι) (q : Mix ι) : 0 ≤ tailMass J q :=
  sum_nonneg (fun j _ => q.property.1 j)

theorem split (J : Finset ι) (q : Mix ι) :
    (∑ j ∈ J, q.val j) + tailMass J q = 1 :=
  (sum_add_sum_compl J _).trans q.property.2

def conditional (J : Finset ι) (q : Mix ι) : Mix ι :=
  if h : tailMass J q = 0 then q else
  ⟨fun j => if j ∈ Jᶜ then q.val j / tailMass J q else 0,
    fun j => by
      change 0 ≤ if j ∈ Jᶜ then q.val j / tailMass J q else 0
      split_ifs
      · exact div_nonneg (q.property.1 _) (tail_nonneg _ _)
      · rfl,
    by
      simp only [sum_ite_mem, univ_inter, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ h⟩

theorem conditional_identity (J : Finset ι) (q : Mix ι) (v : ι → ℝ) :
    tailMass J q * (∑ j, (conditional J q).val j * v j) =
      ∑ j ∈ Jᶜ, q.val j * v j := by
  by_cases hz : tailMass J q = 0
  · rw [hz, zero_mul]
    symm
    refine sum_eq_zero (fun j hj => ?_)
    have hle : q.val j ≤ tailMass J q :=
      single_le_sum (f := fun i => q.val i) (fun i _ => q.property.1 i) hj
    rw [le_antisymm (hle.trans_eq hz) (q.property.1 _), zero_mul]
  · rw [Finset.mul_sum]
    calc
      _ = ∑ j, if j ∈ Jᶜ then q.val j * v j else 0 := by
        refine sum_congr rfl (fun j _ => ?_)
        by_cases hj : j ∈ Jᶜ
        · simp only [conditional,dif_neg hz,if_pos hj]
          field_simp
        · simp only [conditional,dif_neg hz,if_neg hj,zero_mul,mul_zero]
      _ = _ := by simp only [sum_ite_mem,univ_inter]

/-- All deviations are controlled against the *same* fixed candidate opponent. -/
theorem uniform (I : Finset ι) (p : Mix ι) (true est : ι → ℝ) {ρ τ : ℝ}
    (ht : 0 ≤ τ) (hm : tailMass I p ≤ ρ)
    (inside : ∀ i ∈ I, |est i - true i| ≤ ρ*τ)
    (outside : ∀ i ∈ Iᶜ, |est i - true i| ≤ τ) :
    |(∑ i, p.val i * est i) - ∑ i, p.val i * true i| ≤ 2*ρ*τ := by
  have hρ : 0 ≤ ρ := (tail_nonneg I p).trans hm
  have hcore : (∑ i ∈ I, p.val i) ≤ 1 := by
    linarith [split I p,tail_nonneg I p]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul,abs_of_nonneg (p.property.1 _)]
  rw [← sum_add_sum_compl I]
  calc
    _ ≤ (∑ i ∈ I, p.val i*(ρ*τ)) + ∑ i ∈ Iᶜ, p.val i*τ :=
      add_le_add (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (inside i hi) (p.property.1 _)))
        (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (outside i hi) (p.property.1 _)))
    _ ≤ 1*(ρ*τ)+ρ*τ := by
      rw [← sum_mul,← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hcore (mul_nonneg hρ ht))
        (mul_le_mul_of_nonneg_right hm ht)
    _ = _ := by ring

/-- A two-sided estimate covers the local gap, evaluated as any pair of deviations. -/
theorem two_sides {trueU trueL estU estL E : ℝ}
    (upper : |estU-trueU| ≤ E) (lower : |estL-trueL| ≤ E) :
    |(estU-estL)-(trueU-trueL)| ≤ 2*E := by
  rw [abs_le] at *
  constructor <;> linarith

#print axioms conditional_identity
#print axioms uniform
#print axioms two_sides
end
end Paper01.GapCertGap
