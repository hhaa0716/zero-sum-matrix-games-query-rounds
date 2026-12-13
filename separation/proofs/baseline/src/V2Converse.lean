import V2Distribution
namespace Matched
open Finset Paper01 Paper01.FirstReadNormalForm Paper01.ValueQueryModel MeasureTheory
open scoped Classical
noncomputable section

variable {n N R : ℕ} {s Q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def matrix (A : Board n) : MatrixInput n := fun i j => bit A (i,j)
theorem binary (A : Board n) : Paper01.NearModel.Binary (matrix A) := by
  intro i j; unfold matrix bit;split <;> simp

theorem sameTable (A : Board n) : (fun i j => ((matrix A i j:ℚ):ℝ)) = table A := by
  funext i j; simp [matrix,bit,table,val,apply_ite]

def price (N : ℕ) : ℝ := 2/(N+1:ℝ)
def credit (N : ℕ) (hit : Prop) (cost : ℕ) := flag hit - price N * cost

theorem integralCredit (hit : Ω → Prop) (cost : Ω → ℕ)
    (hc : Integrable (fun w => (cost w:ℝ)) μ) (hq : (∫ w, (cost w:ℝ) ∂μ) ≤ Q)
    (mh : MeasurableSet {w | hit w}) (succ : 2/3 ≤ μ.real {w | hit w}) (N : ℕ) :
    Integrable (fun w => credit N (hit w) (cost w)) μ ∧
    2/3 - price N * Q ≤ ∫ w, credit N (hit w) (cost w) ∂μ := by
  have e : (fun w => flag (hit w)) = {w | hit w}.indicator (fun _ => (1:ℝ)) := by
    funext w; by_cases h : hit w <;> simp [flag,h,Set.indicator]
  have hi : Integrable (fun w => flag (hit w)) μ := by
    rw [e]; exact (integrable_const _).indicator mh
  refine ⟨hi.sub (hc.const_mul (price N)),?_⟩
  have ie : (∫ w, flag (hit w) ∂μ) = μ.real {w | hit w} := by
    rw [e]; exact integral_indicator_one mh
  unfold credit
  rw [integral_sub hi (hc.const_mul _),integral_const_mul,ie]
  exact sub_le_sub succ (mul_le_mul_of_nonneg_left hq (by unfold price; positivity))

omit [IsProbabilityMeasure μ] in
theorem averaged {α : Type} [Fintype α] (p : Law α) (g : Ω → α → ℝ) {C : ℝ}
    (h : ∀ a, Integrable (fun w => g w a) μ ∧ C ≤ ∫ w, g w a ∂μ) :
    Integrable (fun w => p.E (g w)) μ ∧ C ≤ ∫ w, p.E (g w) ∂μ := by
  let f (a : α) (w : Ω) := p.wt a * g w a
  have hi (a : α) (_ : a ∈ univ) : Integrable (f a) μ := (h a).1.const_mul _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change C ≤ ∫ w, ∑ a, f a w ∂μ
  rw [integral_finsetSum _ hi]
  simp only [f,integral_const_mul]
  exact (p.const _).symm.le.trans (p.mono fun a => (h a).2)

def Reads (ask : RuleB n) (R : ℕ) (A : Board n) :=
  (addresses (history ask R A)).card

def Score (ask : RuleB n) (out : Hist n → ℝ) (s : ℝ) (R N : ℕ) (A : Board n) :=
  credit N (|out (history ask R A) - value A| ≤ s/2) (Reads ask R A)

theorem Ok.bounded {t : DT n} {S : Finset (Cell n)} (ok : Ok S N t) (A : Board n) :
    |eval t A| ≤ 1 := by
  induction ok with
  | done h => exact h
  | read _ _ _ hl hr => rw [eval];split <;> assumption

theorem decision (ask : RuleB n) (out : Hist n → ℝ) (R N : ℕ) (hs : 0 < s) :
    ∃ t, Ok ∅ N t ∧ ∀ A,
      Score ask out s R N A ≤ (1-eval t A)+flag (1/2-3*s < value A) ∧
      Score ask out s R N A ≤ eval t A + flag (value A < 1/2-s) := by
  let f (tr : Hist n) := flag (1/2-2*s ≤ out tr)
  obtain ⟨t,ok,e⟩ := truncate ask R N f (by intro h;unfold f flag;split <;> norm_num)
  refine ⟨t,ok,fun A => ?_⟩
  have bd := abs_le.mp (ok.bounded A)
  have nn : 0 ≤ price N * Reads ask R A := by unfold price;positivity
  have a := flag_nn (1/2-3*s < value A)
  have b := flag_nn (value A < 1/2-s)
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

/-- A private tape can have its own horizon. On the finite binary domain
there is no need for common bounds across tapes. -/
def Estimator (n : ℕ) (μ : Measure Ω) (s Q : ℝ) : Prop :=
  ∃ (ask : Ω → RuleB n) (out : Ω → Hist n → ℝ) (k : Ω → ℕ),
    ∀ A : Board n,
      let cost := fun w => (Reads (ask w) (k w) A:ℝ)
      let wins := {w | |out w (history (ask w) (k w) A) - value A| ≤ s/2}
      Integrable cost μ ∧ (∫ w, cost w ∂μ) ≤ Q ∧ MeasurableSet wins ∧ (2/3:ℝ) ≤ μ.real wins

omit [IsProbabilityMeasure μ] in
theorem fromPaper [NeZero n] {D : BinaryReduction.WholeWindow.InputClass}
    (alg : FirstReadAlgorithm (n:=n) μ D .value s R Q) : Estimator n μ s Q := by
  obtain ⟨ask,out,valid⟩ := alg
  refine ⟨ask,out,fun _ => R,?_⟩
  intro A
  obtain ⟨_,ic,c,mh,succ⟩ := valid (matrix A)
    (BinaryReduction.WholeWindow.binary_allowed D (binary A))
  have he : {w | BinaryReduction.WholeWindow.Good (matrix A) s .value
      (out w (observe ask R (matrix A) w))} =
      {w | |(show ℝ from out w (history (ask w) R A)) - value A| ≤ s/2} := by
    unfold BinaryReduction.WholeWindow.Good Paper01.NearModel.Good
    rw [sameTable]; rfl
  rw [he] at mh succ
  exact ⟨ic,c,mh,succ⟩

/-- Any two board laws with separated values and indistinguishable fresh-read
trees yield a converse for every round cap and arbitrary private probability
space. Only the original win and cost functions need be measurable. -/
theorem converse [NeZero n] (p q : Law (Board n)) (hs : 0 < s) {e b : ℝ}
    (weak : p.E (fun A => flag (1/2-3*s < value A)) ≤ e)
    (strong : q.E (fun A => flag (value A < 1/2-s)) ≤ e)
    (close : ∀ t, Ok ∅ N t → |p.E (eval t) - q.E (eval t)| ≤ b)
    (alg : Estimator n μ s Q) :
    2*(2/3-price N*Q) ≤ 1+b+2*e := by
  obtain ⟨ask,out,k,valid⟩ := alg
  let g (w : Ω) := Score (ask w) (out w) s (k w) N
  have h (A : Board n) : Integrable (fun w => g w A) μ ∧
      2/3-price N*Q ≤ ∫ w, g w A ∂μ := by
    obtain ⟨ic,c,mh,succ⟩ := valid A
    exact integralCredit _ (fun w => Reads (ask w) (k w) A) ic c mh succ N
  have hp := averaged p g h
  have hq := averaged q g h
  have det (w : Ω) : p.E (g w) + q.E (g w) ≤ 1+b+2*e := by
    obtain ⟨t,ok,bound⟩ := decision (ask w) (out w) (k w) N hs
    have h1 := p.mono (fun A => (bound A).1)
    have h2 := q.mono (fun A => (bound A).2)
    rw [Law.add,← Law.sub,Law.const] at h1
    rw [Law.add] at h2
    unfold g
    linarith only [h1,h2,weak,strong,(abs_le.mp (close t ok)).1]
  have hi := integral_mono (hp.1.add hq.1) (integrable_const _) det
  simp only [Pi.add_apply] at hi
  rw [integral_add hp.1 hq.1] at hi
  simp only [integral_const,probReal_univ,one_smul] at hi
  linarith only [hi,hp.2,hq.2]

#print axioms fromPaper
#print axioms decision
#print axioms converse
end
end Matched

