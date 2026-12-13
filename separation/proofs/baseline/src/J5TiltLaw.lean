import J5State
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

def fair (k : ℕ) (J : Type) [Fintype J] [Nonempty J] := law (base k J)

theorem signsMean (f : ℝ → ℝ) (i : Fin k) :
    ((base k J i).law).E (fun x => f (rad x.2)) = (f 1+f (-1))/2 := by
  rw [base,Phase.fresh]
  simp only [rad,if_true,Bool.false_eq_true,if_false,sum_const,card_univ,nsmul_eq_mul]
  have p : 0 < (Fintype.card J:ℝ) := by positivity
  field_simp

theorem axis (f : ℝ → ℝ) (g : ℝ → ℝ)
    (rel : ∀ s, ((1*f (s+1) + (-1)*f (s+(-1)))/2 =
      (g (s+1)+g (s+(-1)))/2)) :
    (fair k J).E (fun z => S z * f (S z)) =
      (k:ℝ) * (fair k J).E (fun z => g (S z)) := by
  have e (i : Fin k) : (fair k J).E (fun z => rad (z i).2 * f (S z)) =
      (fair k J).E (fun z => g (S z)) := by
    unfold fair law
    rw [Law.fresh _ i,Law.fresh _ i (fun z => g (S z))]
    congr 1
    funext z
    let a := ∑ j ∈ univ.erase i, rad (z j).2
    have d (b : Block J) : S (Function.update z i b) = a + rad b.2 := by
      rw [S,←sum_erase_add _ _ (mem_univ i),Function.update_self]
      exact congrArg (· + _) (sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
    simp only [d,Function.update_self]
    rw [signsMean (fun y => y * f (a+y)) i,signsMean (fun y => g (a+y)) i]
    exact rel a
  have d (z : Hidden k J) : S z * f (S z) = ∑ i, rad (z i).2 * f (S z) := by
    rw [←sum_mul];rfl
  simp only [d]
  rw [Law.sumE (fair k J) (fun i z => rad (z i).2 * f (S z))]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem variance : (fair k J).E (fun z => S z^2) = k := by
  simpa only [←sq,Law.const,mul_one] using axis (k:=k) (J:=J) (fun x => x) (fun _ => 1)
    (by intro s;ring)

theorem fourth : (fair k J).E (fun z => S z^4) ≤ 3*(k:ℝ)^2 := by
  have a := axis (k:=k) (J:=J) (fun x => x^3) (fun x => 3*x^2-2) (by intro s;ring)
  simp only [show ∀ x : ℝ, x*x^3=x^4 by intro x;ring,←Law.sub,Law.smul,Law.const,variance] at a
  linarith [Nat.cast_nonneg (α:=ℝ) k]

def mass (k : ℕ) (J : Type) [Fintype J] [Nonempty J] := (fair k J).E posS

theorem dual : (fair k J).E negS = mass k J := by
  have eq (z : Hidden k J) : posS z - negS z = S z := by
    unfold posS negS
    simp only [max_def];split_ifs <;> linarith
  have z := mean (base k J)
  rw [clean.1] at z
  unfold mass
  symm;apply sub_eq_zero.mp
  rw [Law.sub];simp only [eq];exact z

theorem vital (hk : 0 < k) : √(k:ℝ)/16 ≤ mass k J := by
  let s := √(k:ℝ)
  have p : 0 < s := by unfold s;positivity
  have e : s^2 = k := Real.sq_sqrt (by positivity)
  have point (z : Hidden k J) :
      (k:ℝ)*S z^2 ≤ (4*s^3)*posS z - (2*s^3)*S z + (1/4)*S z^4 := by
    have g : (k:ℝ)*S z^2 ≤ (2*s^3)*|S z|+(1/4)*S z^4 := by
      rw [←e]
      rcases le_total |S z| (2*s) with h|h
      · have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ s^2*|S z| by positivity)
        rw [←sq_abs (S z)]
        nlinarith only [h1,show 0 ≤ S z^4 by positivity]
      · have a : 4*s^2 ≤ S z^2 := by nlinarith [sq_abs (S z)]
        nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg (S z)),show 0 ≤ s^3*|S z| by positivity]
    rw [posS]
    rcases le_total 0 (S z) with h|h
    · rw [max_eq_left h];rw [abs_of_nonneg h] at g;linarith
    · rw [max_eq_right h];rw [abs_of_nonpos h] at g;linarith
  have a := (fair k J).mono point
  have z : (fair k J).E S = 0 := (mean _).trans clean.1
  simp only [Law.smul,Law.add,←Law.sub,z,variance] at a
  apply le_of_mul_le_mul_left _ (show 0 < s^3 by positivity)
  change s^3*(s/16) ≤ s^3*(fair k J).E posS
  linarith only [a,fourth (k:=k) (J:=J),congrArg (fun x : ℝ => x^2) e]

#print axioms vital
end
end J5Hard