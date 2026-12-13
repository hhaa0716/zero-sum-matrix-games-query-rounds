import R5LeafGame

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
variable [NeZero n] [NeZero z]
open MeasureTheory Paper01.ValueQueryModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : BinaryReduction.WholeWindow.InputClass}

theorem deep_aux (C : Fin n → Fin (r+1) → Fin z)
    (hp : 0<p) (hu : p≤1/2) (hd : 0<d) {m : ℕ}
    (big : largeLeaf C m) (sharp : (n:ℝ)*exp (-((m:ℝ)*(p^2/8))) ≤ 1/32)
    (gap : 2*p+s < 1/(↑(r+1:ℕ):ℝ)) {u : ℝ} (lev : ∀ b ≤ k, (limit p d b:ℝ) ≤ u)
    (hr : R ≤ (r+1)*k)
    (alg : FirstReadAlgorithm (n:=n) μ D .value s R (n*q)) :
    2/3+2/3 ≤ 1+1/32 + (↑(r+1:ℕ):ℝ)*(d⁻¹*q + (z:ℝ)⁻¹*q + (z:ℝ)⁻¹*u) := by
  obtain ⟨ask,out,valid⟩ := alg
  let F (w : Ω) := win (ask w) (out w) s R
  let G (w : Ω) (A : Board n) := (Reads (ask w) R A:ℝ)
  have poi (A : Board n) :
      (Integrable (fun w => F w A) μ ∧ 2/3 ≤ ∫ w, F w A ∂μ) ∧
      (Integrable (fun w => G w A) μ ∧ (∫ w, G w A ∂μ) ≤ n*q) := by
    obtain ⟨_,ic,c,mh,succ⟩ := valid (matrix A)
      (BinaryReduction.WholeWindow.binary_allowed D (binary A))
    have he : {w | BinaryReduction.WholeWindow.Good (matrix A) s .value
        (out w (observe ask R (matrix A) w))} =
        {w | |(show ℝ from out w (history (ask w) R A)) - value A| ≤ s/2} := by
      unfold BinaryReduction.WholeWindow.Good Paper01.NearModel.Good
      rw [sameTable]; rfl
    rw [he] at mh succ
    exact ⟨⟨(integrable_const (1:ℝ)).indicator mh,succ.trans_eq (integral_indicator_one mh).symm⟩,ic,c⟩
  have pay (P : Law (Board n)) (a : ℝ) (ha : 0≤a) :
      Integrable (fun w => a*((n:ℝ)⁻¹*P.E (G w))) μ ∧
      (∫ w, a*((n:ℝ)⁻¹*P.E (G w)) ∂μ) ≤ a*q := by
    have hi (A : Board n) (_ : A ∈ univ) := (poi A).2.1.const_mul (P.wt A)
    refine ⟨((integrable_finsetSum _ hi).const_mul _).const_mul _,?_⟩
    rw [integral_const_mul,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ ha
    apply le_trans (b:=(n:ℝ)⁻¹*(n*q))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold Law.E
      rw [integral_finsetSum _ hi]
      simp only [integral_const_mul]
      exact (P.mono (fun A => (poi A).2.2)).trans (P.const _).le
    rw [inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne n : (n:ℝ)≠0)]
  let H (j : Fin (r+1)) (w : Ω) := bill C (ask w) p d R j
  have charge (j) : Integrable (H j) μ ∧
      (∫ w, H j w ∂μ) ≤ d⁻¹*q+(z:ℝ)⁻¹*q := by
    have u1 := pay (family p (fun I W => past C I W j.val)) d⁻¹ (by positivity)
    have u2 := pay (family p (fun I W => fake C I W j)) (z:ℝ)⁻¹ (by positivity)
    refine ⟨u1.1.add u2.1,?_⟩
    unfold H bill useCost
    rw [integral_add u1.1 u2.1]
    exact add_le_add u1.2 u2.2
  have hi (j) (_ : j∈univ) := (charge j).1
  have u1 := averaged (family p (fun I W => past C I W (r+1))) F (fun A => (poi A).1)
  have u2 := averaged (family p (fun I W => fake C I W (Fin.last r))) F (fun A => (poi A).1)
  have b := integral_mono (u1.1.add u2.1)
    ((integrable_const _).add ((integrable_finsetSum _ hi).add (integrable_const _)))
    (fun w => tapeBound C hp hu hd big sharp gap lev hr (ask w) (out w))
  simp only [Pi.add_apply] at b
  have ia : Integrable (fun w => (∑ i, H i w) + (↑(r+1:ℕ):ℝ)*((z:ℝ)⁻¹*u)) μ :=
    (integrable_finsetSum _ hi).add (integrable_const _)
  rw [integral_add u1.1 u2.1,integral_add (integrable_const _) ia,
    integral_add (integrable_finsetSum _ hi) (integrable_const _),integral_finsetSum _ hi] at b
  simp only [integral_const,probReal_univ,one_smul] at b
  have e := sum_le_sum (s:=univ) (fun j _ => (charge j).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  linarith only [b,e,u1.2,u2.2]

theorem deep {m : ℕ} (hp : 0<p) (hu : p≤1/2) (hd : 0<d)
    (fit : z^r*m ≤ n) (sharp : (n:ℝ)*exp (-((m:ℝ)*(p^2/8))) ≤ 1/32)
    (gap : 2*p+s < 1/(r:ℝ)) {u : ℝ} (lev : ∀ b ≤ k, (limit p d b:ℝ) ≤ u)
    (d0 : 100*r*q ≤ d) (z0 : 100*r*(q+u) ≤ z) (rp : 0<r)
    (alg : FirstReadAlgorithm (n:=n) μ D .value s R (n*q)) :
    r*k < R := by
  by_contra! hr
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
  obtain ⟨C,leaf⟩ := buildLeaf fit
  have a := deep_aux C hp hu hd leaf sharp gap lev hr alg
  have b : (↑(r+1:ℕ):ℝ)*q/d ≤ 1/100 := (div_le_iff₀ hd).mpr (by linarith)
  have c : (↑(r+1:ℕ):ℝ)*(q+u)/z ≤ 1/100 :=
    (div_le_iff₀ (show 0 < (z:ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne z))).mpr
      (by linarith)
  rw [div_eq_inv_mul] at b c
  linarith only [a,b,c]

#print axioms deep_aux
#print axioms deep
end
end RoundBudget

