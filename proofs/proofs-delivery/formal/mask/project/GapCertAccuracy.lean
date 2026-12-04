import GapCertGap
import GapCertSampling
import GapCertQueries

/-! Core-exact and stratified estimates give a certificate uniformly over local
deviations against the two candidates selected before the validation draw. -/
namespace Paper01.GapCertAccuracy
open Finset Upper.IntervalSolver GapCertGap GapCertQueries GapCertSampling
noncomputable section
variable {n k : ℕ}

def boards (A : Board n) : Fin 4 → Board n :=
  ![A,A,(fun j i => A i j),(fun j i => A i j)]

def laws (I J : Finset (Fin n)) (p q : Mix (Fin n)) : Fin 4 → Mix (Fin n) :=
  ![conditional J q,q,conditional I p,p]

def linear (w : Mix (Fin n)) (g : Fin n → ℝ) : ℝ := ∑ i, w.val i * g i

def Accurate (A : Board n) (I J : Finset (Fin n)) (p q : Mix (Fin n))
    (ρ τ : ℝ) (rT rA cT cA : Fin k → Fin n) : Prop :=
  ∀ a b : Mix (Fin n), tailMass I a ≤ ρ → tailMass J b ≤ ρ →
    |(linear a (est A I J q.val cT cA) -
        linear b (est (fun j i => A i j) J I p.val rT rA)) -
      (linear a (fullMean A q.val) - linear b (fullMean (fun j i => A i j) p.val))| ≤
      4*ρ*τ

private theorem pure_core (A : Board n) (I J : Finset (Fin n)) (q : Mix (Fin n))
    (cT cA : Fin k → Fin n) {τ ρ : ℝ} (ht : 0 ≤ τ) (hq : tailMass J q ≤ ρ)
    (good : ∀ i, |emp A cT i - fullMean A (conditional J q).val i| ≤ τ)
    (i : Fin n) (hi : i ∈ I) :
    |est A I J q.val cT cA i - fullMean A q.val i| ≤ ρ*τ := by
  have splitA : (∑ j ∈ J, q.val j * A i j) +
      tailMass J q * fullMean A (conditional J q).val i = fullMean A q.val i := by
    rw [fullMean,conditional_identity]
    exact sum_add_sum_compl J _
  simp only [est,if_pos hi]
  change |(∑ j ∈ J, q.val j * A i j) + tailMass J q * emp A cT i - _| ≤ _
  rw [← splitA]
  have diff (a m x y : ℝ) : a+m*x-(a+m*y)=m*(x-y) := by ring
  rw [diff,abs_mul,abs_of_nonneg (tail_nonneg ..)]
  exact (mul_le_mul_of_nonneg_left (good i) (tail_nonneg ..)).trans
    (mul_le_mul_of_nonneg_right hq ht)

private theorem one_side (A : Board n) (I J : Finset (Fin n)) (q a : Mix (Fin n))
    (cT cA : Fin k → Fin n) {ρ τ : ℝ} (ht : 0 ≤ τ) (ha : tailMass I a ≤ ρ)
    (hq : tailMass J q ≤ ρ)
    (tail : ∀ i, |emp A cT i - fullMean A (conditional J q).val i| ≤ τ)
    (all : ∀ i, |emp A cA i - fullMean A q.val i| ≤ τ) :
    |linear a (est A I J q.val cT cA) - linear a (fullMean A q.val)| ≤ 2*ρ*τ := by
  apply uniform I a _ _ ht ha (pure_core A I J q cT cA ht hq tail)
  intro i hi
  simpa only [est,if_neg (mem_compl.mp hi)] using all i

theorem on_good [NeZero n] (A : Board n) (I J : Finset (Fin n)) (p q : Mix (Fin n))
    {ρ τ δ : ℝ} (ht : 0 ≤ τ) (hp : tailMass I p ≤ ρ) (hq : tailMass J q ≤ ρ)
    (u : unitInterval) (good : Good (boards A) (laws I J p q) τ δ u) :
    Accurate A I J p q ρ τ (sample ((laws I J p q) 2) τ δ u)
      (sample ((laws I J p q) 3) τ δ u) (sample ((laws I J p q) 0) τ δ u)
      (sample ((laws I J p q) 1) τ δ u) := by
  intro a b ha hb
  have h1 := one_side A I J q a _ _ ht ha hq (good 0) (good 1)
  have h2 := one_side (fun j i => A i j) J I p b _ _ ht hb hp (good 2) (good 3)
  exact (two_sides h1 h2).trans_eq (by ring)

#print axioms on_good
end
end Paper01.GapCertAccuracy
