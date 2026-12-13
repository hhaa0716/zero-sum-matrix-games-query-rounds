import Edge2CoarseKernel
import Edge2Marks

namespace Edge2.Coarse
open Finset
noncomputable section
variable {n m : ℕ} {π : ℝ} {s : Rates}
def rowRate (s : Rates) (b : Bool) := if b then s.q else s.p
def given (n : ℕ) (s : Rates) (H : Row m) : Board m n → ℝ :=
  product (fun i => bits (fun _ => rowRate s (H i)))
def priorLaw (m n : ℕ) (s : Rates) (π : ℝ) : Board m n → ℝ :=
  density s (fun _ => prior π)
theorem givenDist (hs : OK s) (H : Row m) (n : ℕ) :
    Dist (given n s H) := by
  apply productDist
  intro i
  apply bitsDist
  intro _
  unfold rowRate
  split
  · exact ⟨hs.hq.1.le,hs.hq.2.le⟩
  · exact ⟨hs.hp.1.le,hs.hp.2.le⟩

theorem conditional (s : Rates) (π : ℝ) (B : Board m n) :
    priorLaw m n s π B = E (marks m π) (fun H => given n s H B) := by
  let A (i : Fin m) (b : Bool) := atom π b * bits (fun _ => rowRate s b) (B i)
  have e (i : Fin m) : law s (prior π) (B i) = ∑ b, A i b := by
    have eq (p : ℝ) : full p (prior (n:=n) π) = fun _ => p := by funext;simp [full,prior]
    rw [law,eq,eq]
    simp [A,rowRate,atom,prior,add_comm]
  unfold priorLaw density product
  simp only [e]
  rw [Fintype.prod_sum A]
  apply sum_congr rfl
  intro H _
  unfold A
  rw [prod_mul_distrib];rfl

theorem marginal (s : Rates) (π : ℝ) (f : Board m n → ℝ) :
    E (priorLaw m n s π) f = E (marks m π) (fun H => E (given n s H) f) := by
  unfold E
  simp only [conditional,E,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

/-- No binomial concentration is required. Markov controls a large
number of marked rows. The fewer-marks case is treated by symmetry. -/
theorem mixBound (hs : OK s) (hπ : Strict π)
    {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 ≤ δ) (f : Board m n → Prop)
    (h : ∀ H : Row m, (hits H).card ≤ k → E (given n s H) (fun B => flag (f B)) ≤ δ) :
    E (priorLaw m n s π) (fun B => flag (f B)) ≤ δ + m*π/k := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have e (H : Row m) : E (given n s H) (fun B => flag (f B)) ≤
      δ + (1/(k:ℝ))*(hits H).card := by
    by_cases le : (hits H).card ≤ k
    · exact (h H le).trans (le_add_of_nonneg_right (by positivity))
    have hD := givenDist hs H n
    have b := hD.mono (fun B => flag_le (f B))
    rw [hD.const] at b
    apply b.trans
    apply le_add_of_nonneg_of_le hδ
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hK,one_mul]
    exact_mod_cast (le_of_not_ge le)
  rw [marginal]
  have out := (marksDist m hπ).mono e
  rw [E_add,(marksDist m hπ).const,E_scale,markMean _ hπ] at out
  exact out.trans_eq (by ring)

#print axioms conditional
#print axioms mixBound
end
end Edge2.Coarse
