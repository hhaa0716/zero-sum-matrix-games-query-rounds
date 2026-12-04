import Mathlib

/-! One-batch testing of an unknown biased row. For a fixed private tape,
the query mask and the light rows are fixed. The observation can be coarsened
by an arbitrary randomized test g with values in the unit interval. -/
namespace Paper01.CertLowerMixture
open Finset
noncomputable section
variable {X J : Type*} [Fintype X]

def avg (w f : X → ℝ) : ℝ := ∑ z, w z * f z

private lemma avg_add (w f g : X → ℝ) :
    avg w (fun z => f z + g z) = avg w f + avg w g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

private lemma avg_const_mul (w f : X → ℝ) (c : ℝ) :
    avg w (fun z => c * f z) = c * avg w f := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private lemma avg_sum (w : X → ℝ) (s : Finset J) (f : J → X → ℝ) :
    avg w (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, avg w (f i) := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_comm

private lemma avg_mono (w f g : X → ℝ) (hw : ∀ z, 0 ≤ w z)
    (h : ∀ z, f z ≤ g z) : avg w f ≤ avg w g :=
  Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (h z) (hw z))

/-- For a probability vector and a bounded event test, square its signed
response and apply positivity of the centered quadratic. -/
theorem event_sq (w h g : X → ℝ) (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1) :
    avg w (fun z => h z*g z)^2 ≤ avg w (fun z => h z^2) := by
  let v := avg w (fun z => h z*g z)
  have non : 0 ≤ ∑ z, w z*(h z*g z-v)^2 :=
    Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (sq_nonneg _))
  have id (z : X) : w z*(h z*g z-v)^2 =
      w z*(h z*g z)^2 - 2*v*(w z*(h z*g z)) + v^2*w z := by ring
  simp only [id,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,tot,mul_one] at non
  change 0 ≤ avg w (fun z => (h z*g z)^2) - 2*v*v + v^2 at non
  change v^2 ≤ _
  apply le_trans (b := avg w (fun z => (h z*g z)^2)) (by linarith)
  apply avg_mono _ _ _ hw
  intro z
  rw [mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  nlinarith [hg1 z,mul_nonneg (hg0 z) (sub_nonneg.mpr (hg1 z))]

/-- Mean square of the sum of centered independent-row likelihoods.
Pairwise orthogonality on the light rows suffices. -/
theorem orthogonal_square (w : X → ℝ) (s : Finset J) (f : J → X → ℝ)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → avg w (fun z => f i z*f j z) = 0) :
    avg w (fun z => (∑ i ∈ s, f i z)^2) = ∑ i ∈ s, avg w (fun z => (f i z)^2) := by
  classical
  have expand (z : X) :
      (∑ i ∈ s, f i z)^2 = ∑ i ∈ s, ∑ j ∈ s, f i z*f j z := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [expand,avg_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · exact fun j hj hji => orth i hi j hj (Ne.symm hji)
  · exact fun h => (h hi).elim

/-- Unnormalized one-sided Le Cam contrast. The large rows each cost one,
and the light rows contribute at most the square root of their aggregate
second moment. Negating the test gives the reverse contrast. -/
theorem truncated [Fintype J] [DecidableEq J]
    (w g : X → ℝ) (L : J → X → ℝ) (s : Finset J) (M : ℝ)
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1)
    (hL : ∀ i z, 0 ≤ L i z) (hmean : ∀ i, avg w (L i) = 1)
    (diag : ∀ i ∈ s, avg w (fun z => (L i z - 1)^2) ≤ M)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      avg w (fun z => (L i z-1)*(L j z-1)) = 0) :
    (∑ i, avg w (fun z => (L i z-1)*g z))
        ≤ (sᶜ.card : ℝ) + Real.sqrt ((s.card : ℝ)*M) := by
  classical
  let f := fun i z => L i z - 1
  let term := fun i => avg w (fun z => f i z*g z)
  have hvar := orthogonal_square w s f orth
  have lowvar : avg w (fun z => (∑ i ∈ s, f i z)^2) ≤ (s.card:ℝ)*M := by
    rw [hvar]
    exact (Finset.sum_le_sum diag).trans_eq (by simp)
  have small := event_sq w (fun z => ∑ i ∈ s, f i z) g hw tot hg0 hg1
  have split (z : X) : (∑ i ∈ s, f i z)*g z = ∑ i ∈ s, f i z*g z := Finset.sum_mul _ _ _
  simp only [split,avg_sum] at small
  have light : ∑ i ∈ s, term i ≤ Real.sqrt ((s.card:ℝ)*M) :=
    Real.le_sqrt_of_sq_le (small.trans lowvar)
  have high : ∑ i ∈ sᶜ, term i ≤ (sᶜ.card:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ sᶜ, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change avg w (fun z => (L i z-1)*g z) ≤ 1
        apply le_trans (b := avg w (L i)) _ (hmean i).le
        apply avg_mono _ _ _ hw
        intro z
        nlinarith [hL i z,hg0 z,mul_nonneg (hL i z) (sub_nonneg.mpr (hg1 z))]
      _ = _ := by simp
  change (∑ i, term i) ≤ _
  rw [← Finset.sum_add_sum_compl s]
  linarith

private lemma avg_sub (w f g : X → ℝ) :
    avg w (fun z => f z - g z) = avg w f - avg w g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

/-- Raw uncentered moments as produced by product-Bernoulli likelihoods.
The right-hand second moment is intentionally not sharpened by subtracting 1. -/
theorem raw [Fintype J] [DecidableEq J]
    (w g : X → ℝ) (L : J → X → ℝ) (s : Finset J) (M : ℝ)
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1)
    (hL : ∀ i z, 0 ≤ L i z) (hmean : ∀ i, avg w (L i) = 1)
    (diag : ∀ i ∈ s, avg w (fun z => (L i z)^2) ≤ M)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → avg w (fun z => L i z*L j z) = 1) :
    (∑ i, (avg w (fun z => L i z * g z) - avg w g))
        ≤ (sᶜ.card : ℝ) + Real.sqrt ((s.card : ℝ)*M) := by
  have eone : avg w (fun _ => 1) = 1 := by simpa [avg] using tot
  have centered (i : J) (hi : i ∈ s) :
      avg w (fun z => (L i z - 1)^2) ≤ M := by
    have id (z : X) : (L i z - 1)^2 = (L i z)^2 - 2*L i z + 1 := by ring
    simp only [id,avg_add,avg_sub,avg_const_mul,hmean,eone]
    linarith [diag i hi]
  have cross (i : J) (hi : i ∈ s) (j : J) (hj : j ∈ s) (hne : i ≠ j) :
      avg w (fun z => (L i z - 1)*(L j z - 1)) = 0 := by
    have id (z : X) : (L i z - 1)*(L j z - 1) = L i z*L j z-L i z-L j z+1 := by ring
    simp only [id,avg_add,avg_sub,hmean,eone,orth i hi j hj hne]
    ring
  have res := truncated w g L s M hw tot hg0 hg1 hL hmean centered cross
  simpa only [sub_mul,one_mul,avg_sub] using res

#print axioms raw
end
end Paper01.CertLowerMixture
