import Batch2Saturate

/-! A deterministic adversary. Keep all old payoffs exact while steering
the hindsight distribution in a new direction at small squared cost. -/
namespace Batch2.Lower
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {p x : I → ℝ} {d : ℕ} {h : ℝ}

def power (p : I → ℝ) := ∑ i, (p i)^2

theorem direction (p x : I → ℝ) (V : Fin d → I → ℝ) :
    ∃ z : I → ℝ, (∀ i, |z i| ≤ 1) ∧ E x z ≤ 0 ∧ E p z = 0 ∧
    (∑ i, z i * (p i)^2) = 0 ∧ (∀ j, ∑ i, z i * (p i * V j i) = 0) ∧
    (univ.filter (fun i => |z i| < 1)).card ≤ d+2 := by
  let W := fun i => (fun j : Option (Option (Fin d)) =>
    match j with
    | none => p i
    | some none => (p i)^2
    | some (some k) => p i * V k i)
  obtain ⟨z,b,orth,k⟩ := saturate W
  have z0 : E p z = 0 := by simpa only [E,W,mul_comm] using orth none
  have z1 : ∑ i, z i*(p i)^2 = 0 := orth (some none)
  have z2 (j : Fin d) : ∑ i, z i * (p i * V j i) = 0 := orth (some (some j))
  have cnt : (univ.filter (fun i => |z i| < 1)).card ≤ d+2 := by
    simpa only [Fintype.card_option,Fintype.card_fin] using k
  by_cases e : E x z ≤ 0
  · exact ⟨z,b,e,z0,z1,z2,cnt⟩
  refine ⟨fun i => -z i,fun i => by simpa using b i,?_,?_,?_,?_,?_⟩
  · simpa only [E,mul_neg,sum_neg_distrib,neg_nonpos] using (le_of_not_ge e)
  · simp only [E,mul_neg,sum_neg_distrib,show ∑ i, p i*z i = 0 from z0,neg_zero]
  · simp only [neg_mul,sum_neg_distrib,z1,neg_zero]
  · intro j;simp only [neg_mul,sum_neg_distrib,z2,neg_zero]
  · simpa only [abs_neg] using cnt

theorem energy (hp : Prob p) (z : I → ℝ) (b : ∀ i, |z i| ≤ 1)
    (k : (univ.filter (fun i => |z i| < 1)).card ≤ d+2)
    (small : ((d:ℝ)+2)*power p ≤ 1/4) :
    1/2 ≤ E p (fun i => (z i)^2) := by
  let S := univ.filter (fun i => |z i| < 1)
  have c : (∑ i ∈ S, p i)^2 ≤ (S.card:ℝ) * ∑ i ∈ S, (p i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) p
  have a : (S.card:ℝ) ≤ d+2 := by exact_mod_cast k
  have q : ∑ i ∈ S, (p i)^2 ≤ power p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have r := c.trans ((mul_le_mul a q (sum_nonneg fun i _ => sq_nonneg _) (by positivity)).trans small)
  have le : ∑ i ∈ S, p i ≤ 1/2 := by nlinarith
  have p1 : ∑ i, p i ≤ E p (fun i => (z i)^2) + ∑ i ∈ S, p i := by
    unfold E S
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases e : |z i| < 1
    · rw [if_pos e];exact le_add_of_nonneg_left (mul_nonneg (hp.1 _) (sq_nonneg _))
    · have l := le_antisymm (b i) (le_of_not_gt e)
      dsimp only
      rw [if_neg e,← sq_abs,l,one_pow,mul_one,add_zero]
  linarith [hp.2]

theorem increment (hp : Prob p) (x : I → ℝ) (V : Fin d → I → ℝ)
    (hh : 0 ≤ h) (h1 : h ≤ 1) (small : ((d:ℝ)+2)*power p ≤ 1/4) :
    ∃ q u : I → ℝ, Prob q ∧ (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
      (Prob x → E x u ≤ 1/2) ∧ 1/2+h/4 ≤ E q u ∧
      (∀ j, E q (V j) = E p (V j)) ∧ power q ≤ (1+h^2)*power p := by
  obtain ⟨z,b,n,e,g,f,k⟩ := direction p x V
  let q := fun i => p i * (1+h*z i)
  let u := fun i => (1+z i)/2
  have hq : Prob q := by
    constructor
    · intro i
      apply mul_nonneg (hp.1 i)
      nlinarith [(abs_le.mp (b i)).1]
    · have eq (i : I) : q i = p i+h*(p i*z i) := by unfold q;ring
      simp only [eq,sum_add_distrib,← mul_sum,hp.2,show ∑ i,p i*z i = 0 from e,mul_zero,add_zero]
  have gu (y : I → ℝ) (hy : Prob y) : E y u = (1+E y z)/2 := by
    simp only [E,u,← mul_div_assoc,mul_add,mul_one,← sum_div,sum_add_distrib,hy.2]
  refine ⟨q,u,hq,?_,?_,?_,?_,?_⟩
  · intro i;unfold u;constructor <;> linarith [abs_le.mp (b i)]
  · intro hx;rw [gu _ hx];linarith
  · have c : E q z = E p z + h * E p (fun i => z i ^ 2) := by
      simp only [E,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold q;ring
    rw [gu _ hq,c,e]
    nlinarith [energy hp z b k small]
  · intro j
    calc
      _ = E p (V j) + h * ∑ i, z i * (p i * V j i) := by
        simp only [E,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by unfold q;ring
      _ = _ := by rw [f,mul_zero,add_zero]
  · calc
      _ ≤ (1+h^2) * power p + (2*h) * ∑ i, z i*(p i)^2 := by
        simp only [power,mul_sum,← sum_add_distrib]
        apply sum_le_sum
        intro i _
        have h2 : (z i)^2 ≤ 1 := by nlinarith [abs_le.mp (b i)]
        unfold q
        nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (h*p i))]
      _ = _ := by rw [g,mul_zero,add_zero]

#print axioms direction
#print axioms energy
#print axioms increment
end
end Batch2.Lower

