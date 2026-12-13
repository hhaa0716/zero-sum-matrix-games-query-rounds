import R5Expose

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
variable [NeZero n] [NeZero z]
variable (C : Fin n → Fin r → Fin z) (ask : RuleB n)

omit [NeZero n] in
theorem reads_mono (ask : RuleB n) (A : Board n) : Monotone (fun u => Reads ask u A) := by
  apply monotone_nat_of_le_succ
  intro u
  rw [next_cost]
  omega

theorem use_mono (P : (Fin r → Fin n) → (Fin r → Fin z) → Mask n) (p : ℝ)
    {a b : ℕ} (h : a≤b) : useCost ask p P a ≤ useCost ask p P b :=
  Law.mono _ (fun A => Nat.cast_le.mpr (reads_mono ask A h))

theorem use_nn (P : (Fin r → Fin n) → (Fin r → Fin z) → Mask n) (p : ℝ) (a : ℕ) :
    0 ≤ useCost ask p P a :=
  (Law.const (family p P) 0).symm.le.trans (Law.mono _ (fun _ => Nat.cast_nonneg _))

def bill (p d : ℝ) (R : ℕ) (j : Fin r) :=
  d⁻¹*((n:ℝ)⁻¹*useCost ask p (fun I W => past C I W j.val) R) +
  (z:ℝ)⁻¹*((n:ℝ)⁻¹*useCost ask p (fun I W => fake C I W j) R)

theorem roll (hp : 0<p) (hu : p≤1) (hd : 0<d)
    {u : ℝ} (lev : ∀ b ≤ k, (limit p d b:ℝ) ≤ u)
    (j : Fin r) (R : ℕ) :
    exposure C ask p (min ((j.val+1)*k) R) j ≤ risk C ask p (min (j.val*k) R) j +
    d⁻¹*((n:ℝ)⁻¹*useCost ask p (fun I W => past C I W j.val) R) + (z:ℝ)⁻¹*u := by
  let t := min (j.val*k) R
  let a := min ((j.val+1)*k) R
  have h : t ≤ a := by unfold t a;rw [Nat.add_mul];omega
  have b : a-t ≤ k := by unfold t a;rw [Nat.add_mul,Nat.one_mul];omega
  have e := expose C ask hp hu hd t (a-t) j
  rw [Nat.add_sub_of_le h] at e
  apply e.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (lev _ b) (by positivity))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (use_mono ask _ _ (min_le_right _ _)) (by positivity)) (by positivity))

theorem chain (C : Fin n → Fin (r+1) → Fin z)
    (hp : 0<p) (hu : p≤1) (hd : 0<d)
    {u : ℝ} (lev : ∀ b ≤ k, (limit p d b:ℝ) ≤ u)
    (hr : R ≤ (r+1)*k) :
    exposure C ask p R (Fin.last r) ≤
    (∑ j, bill C ask p d R j) + (↑(r+1:ℕ):ℝ)*((z:ℝ)⁻¹*u) := by
  let X := fun j : Fin (r+1) => exposure C ask p (min ((j.val+1)*k) R) j
  let Y := fun j : Fin (r+1) => risk C ask p (min (j.val*k) R) j
  let B := fun j : Fin (r+1) => d⁻¹*((n:ℝ)⁻¹*useCost ask p (fun I W => past C I W j.val) R)
  let F := fun j : Fin (r+1) => (z:ℝ)⁻¹*((n:ℝ)⁻¹*useCost ask p (fun I W => fake C I W j) R)
  have a : ∑ j, X j ≤ (∑ j, Y j) + (∑ j, B j) + (↑(r+1:ℕ):ℝ)*((z:ℝ)⁻¹*u) := by
    have b (j) (_ : j∈univ) : X j ≤ Y j + B j + (z:ℝ)⁻¹*u := roll C ask hp hu hd lev j R
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum b
  have b (j : Fin r) : Y j.succ ≤ X j.castSucc + F j.castSucc := by
    apply le_trans (advance C ask hp hu (min ((j.val+1)*k) R) j.castSucc j.succ rfl)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (use_mono ask _ _ (min_le_right _ _)) (by positivity)) (by positivity))
  have z0 : Y 0 = 0 := by simp [Y,risk,touch,history,run,addresses,avg]
  have z1 : X (Fin.last r) = exposure C ask p R (Fin.last r) := by simp [X,min_eq_right hr]
  have nn : 0 ≤ F (Fin.last r) := mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (use_nn ask _ _ _))
  have e := sum_le_sum (s:=univ) (fun j _ => b j)
  rw [sum_add_distrib] at e
  rw [Fin.sum_univ_castSucc X,Fin.sum_univ_succ Y,z0,z1] at a
  have id : ∑ j, bill C ask p d R j = (∑ j,B j)+(∑ j,F j) := sum_add_distrib
  rw [id,Fin.sum_univ_castSucc F]
  linarith only [a,e,nn]

#print axioms roll
#print axioms chain
end
end RoundBudget

