import J5Challenge
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

open MeasureTheory
variable {m : ℕ} {s Q : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem dichotomy (ask : RuleB n) (out : Hist n → ℝ) (R N : ℕ) (hs : 0 < s) :
    ∃ t, Ok ∅ N t ∧ ∀ A,
      Score ask out s R N A ≤ (1-eval t A)+flag (1/2 < value A) ∧
      Score ask out s R N A ≤ eval t A + flag (value A < 1/2+2*s) := by
  let f (tr : Hist n) := flag (1/2+s ≤ out tr)
  obtain ⟨t,ok,e⟩ := truncate ask R N f (by intro h;unfold f flag;split <;> norm_num)
  refine ⟨t,ok,fun A => ?_⟩
  have bd := abs_le.mp (ok.bounded A)
  have nn : 0 ≤ price N * Reads ask R A := by unfold price;positivity
  have a := flag_nn (1/2 < value A)
  have b := flag_nn (value A < 1/2+2*s)
  unfold Score credit
  by_cases h : Reads ask R A ≤ N
  · rw [e A h]
    unfold f flag
    have hab := le_abs_self (out (history ask R A) - value A)
    have hba := neg_le_abs (out (history ask R A) - value A)
    split_ifs <;> constructor <;> linarith
  · have hp : 2 ≤ price N * Reads ask R A := by
      unfold price
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have he : (N:ℝ)+1 ≤ Reads ask R A := by exact_mod_cast (show N+1 ≤ Reads ask R A by omega)
      linarith
    have bound (x : Prop) : flag x ≤ 1 := by unfold flag;split <;> simp
    have hi := bound (|out (history ask R A) - value A| ≤ s/2)
    constructor <;> linarith


namespace Plan
variable [NeZero m] [NeZero k] (P : Plan m k n J s)

include P in
theorem creditBound (hs : 0 < s) (hc : (N:ℝ) ≤ m * limit k J / 64)
    (alg : Estimator n μ s Q) :
    2*(2/3-price N*Q) ≤ 1+1/8+1/32 := by
  obtain ⟨ask,out,k',valid⟩ := alg
  let g (w : Ω) (A : Data m k J) := Score (ask w) (out w) s (k' w) N (P.build A)
  have h (A : Data m k J) : Integrable (fun w => g w A) μ ∧
      2/3-price N*Q ≤ ∫ w, g w A ∂μ := by
    obtain ⟨ic,c,mh,succ⟩ := valid (P.build A)
    exact integralCredit _ (fun w => Reads (ask w) (k' w) (P.build A)) ic c mh succ N
  let p := nullLaw m k J
  let q := someLaw m k J
  have hp := averaged p g h
  have hq := averaged q g h
  have det (w : Ω) : p.E (g w) + q.E (g w) ≤ 1+1/8+1/32 := by
    obtain ⟨t,ok,bound⟩ := dichotomy (ask w) (out w) (k' w) N hs
    have h1 := p.mono (fun A => (bound (P.build A)).1)
    have h2 := q.mono (fun A => (bound (P.build A)).2)
    rw [Law.add,← Law.sub,Law.const] at h1
    rw [Law.add] at h2
    dsimp only [g,p,q] at *
    linarith only [h1,h2,P.low,P.high,P.close ok hc]
  have hi := integral_mono (hp.1.add hq.1) (integrable_const _) det
  simp only [Pi.add_apply] at hi
  rw [integral_add hp.1 hq.1] at hi
  simp only [integral_const,probReal_univ,one_smul] at hi
  linarith only [hi,hp.2,hq.2]

include P in
theorem lower (hs : 0 < s) (alg : Estimator n μ s Q) :
    (m:ℝ)*k*width J / 10^11 ≤ Q := by
  let M := m*limit k J/64
  let N := ⌊M⌋₊
  have p : 0 < limit k J := limit_pos
  have h := creditBound P hs (Nat.floor_le (by unfold M;positivity : 0 ≤ M)) alg
  have hq : (1:ℝ)/20 ≤ price N * Q := by linarith
  unfold price at hq
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hq
  have hfloor : M < (N:ℝ)+1 := Nat.lt_floor_add_one _
  unfold M limit at hfloor
  have z : 0 ≤ (m:ℝ)*k*width J := mul_nonneg (by positivity) width_pos.le
  linarith only [hq,hfloor,z]

#print axioms lower
end Plan
end
end J5Hard