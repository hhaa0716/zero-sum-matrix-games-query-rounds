import R5Hard
import R5Contrast

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

open MeasureTheory Paper01.ValueQueryModel
variable {d : ℝ}

theorem firstPair [NeZero n] (hp : 0 < p) (hu : p ≤ 1/2) (gap : s+2*p<1)
    (hd : 0 < d) (hn : 8192 ≤ (n:ℝ)*p^4) (ask : RuleB n) (out : Hist n → ℝ) (t : ℕ) :
    (weak n p).E (fun A => n * win ask out s t A - (9*d⁻¹)*(Reads ask t A:ℝ)) +
    (∑ i, (plant p i).E (win ask out s t)) ≤ 35*(n:ℝ)/32 + 4*(p⁻¹ ^ limit p d t) := by
  let f := fun x => flag (1-s/2 ≤ out x)
  have a := hardTest hp (by linarith) hd ask t f (fun _ => flag_nn _)
    (fun x => by unfold f flag; split <;> norm_num)
  have strong (i : Fin n) :
      (plant p i).E (win ask out s t) ≤ (plant p i).E (fun A => f (history ask t A)) := by
    apply Law.mono_on
    intro A h
    apply bad_of
    intro bad ok
    linarith [(abs_le.mp ok).1,strongRow i A h]
  have w : (weak n p).E (win ask out s t) +
      (weak n p).E (fun A => f (history ask t A)) ≤ 1+1/32 := by
    rw [←Law.add]
    apply le_trans (b:=(weak n p).E (fun A => 1+flag (2*p < value A)))
    · apply Law.mono
      intro A
      have v := le_abs_self (out (history ask t A) - value A)
      unfold win f flag
      split_ifs <;> linarith
    rw [Law.add,Law.const]
    exact add_le_add le_rfl (smallTail hp hu hn)
  rw [←Law.sub,Law.smul,Law.smul]
  linarith only [a,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg n),
    sum_le_sum (s:=univ) (fun i _ => strong i)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : BinaryReduction.WholeWindow.InputClass}

/-- No private-tape observation or intermediate likelihood needs to be measurable. -/
theorem rounds_cost [NeZero n] (hp : 0 < p) (hu : p ≤ 1/2) (gap : s+2*p<1)
    (hq : 1 ≤ q) (hn : 8192 ≤ (n:ℝ)*p^4)
    (alg : FirstReadAlgorithm (n:=n) μ D .value s R (n*q)) :
    (n:ℝ) ≤ 100 * p⁻¹ ^ limit p (1000*q) R := by
  obtain ⟨ask,out,valid⟩ := alg
  let d := 1000*q
  let F (w : Ω) := win (ask w) (out w) s R
  let G (w : Ω) (A : Board n) := n * F w A - (9*d⁻¹)*(Reads (ask w) R A:ℝ)
  have hd : 0 < d := by unfold d;linarith
  have poi (A : Board n) :
      (Integrable (fun w => F w A) μ ∧ 2/3 ≤ ∫ w, F w A ∂μ) ∧
      (Integrable (fun w => G w A) μ ∧ n*(2/3)-(9*d⁻¹)*(n*q) ≤ ∫ w, G w A ∂μ) := by
    obtain ⟨_,ic,c,mh,succ⟩ := valid (matrix A)
      (BinaryReduction.WholeWindow.binary_allowed D (binary A))
    have he : {w | BinaryReduction.WholeWindow.Good (matrix A) s .value
        (out w (observe ask R (matrix A) w))} =
        {w | |(show ℝ from out w (history (ask w) R A)) - value A| ≤ s/2} := by
      unfold BinaryReduction.WholeWindow.Good Paper01.NearModel.Good
      rw [sameTable]; rfl
    rw [he] at mh succ
    let cost := fun w => (Reads (ask w) R A : ℝ)
    have hi : Integrable cost μ := ic
    have hc : (∫ w, cost w ∂μ) ≤ n*q := c
    have iF : Integrable (fun w => F w A) μ := (integrable_const (1:ℝ)).indicator mh
    have sF : 2/3 ≤ ∫ w, F w A ∂μ := succ.trans_eq (integral_indicator_one mh).symm
    refine ⟨⟨iF,sF⟩,(iF.const_mul _).sub (hi.const_mul _),?_⟩
    change _ ≤ ∫ w, (n:ℝ)*F w A - (9*d⁻¹)*cost w ∂μ
    rw [integral_sub (iF.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left sF (by positivity))
      (mul_le_mul_of_nonneg_left hc (by positivity))
  have wg := averaged (weak n p) G (fun A => (poi A).2)
  have sf (i : Fin n) := averaged (plant p i) F (fun A => (poi A).1)
  have si (i) (_ : i ∈ univ) := (sf i).1
  have det (w : Ω) : (weak n p).E (G w) + (∑ i, (plant p i).E (F w)) ≤
      35*(n:ℝ)/32 + 4*(p⁻¹ ^ limit p (1000*q) R) :=
    firstPair hp hu gap hd hn (ask w) (out w) R
  have z := integral_mono (wg.1.add (integrable_finsetSum _ si)) (integrable_const _) det
  simp only [Pi.add_apply] at z
  rw [integral_add wg.1 (integrable_finsetSum _ si),integral_finsetSum _ si] at z
  simp only [integral_const,probReal_univ,one_smul] at z
  have y := sum_le_sum (s:=univ) (fun i _ => (sf i).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at y
  have id : (9*d⁻¹)*(n*q) = 9*(n:ℝ)/1000 := by
    have h : q≠0 := by linarith
    unfold d
    field_simp
  linarith only [z,y,id,wg.2,Nat.cast_nonneg (α:=ℝ) n]

#print axioms firstPair
#print axioms rounds_cost
end
end RoundBudget

