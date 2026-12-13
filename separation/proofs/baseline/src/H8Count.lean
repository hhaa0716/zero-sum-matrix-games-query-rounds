import H8Rows

namespace Matched.Rare
open Paper01 Paper01.PathCollision Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {m n : ℕ} {s Q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def charge (m : ℕ) (x y : ℝ) := (2*(m:ℝ)/3)*(x+y-1) - (m:ℝ)/9

theorem row [NeZero m] (a : RuleB n) (out : Hist n → ℝ) (R : ℕ) (j : Fin m ↪ Fin n)
    (i : Fin n) (hs : s < 1/(m:ℝ)) :
    ∑ f, charge m (win a out s R (holes j f)) (win a out s R (filled j f i)) ≤
      2*∑ f, toll a R j f i := by
  let g := fun f => win a out s R (holes j f) + win a out s R (filled j f i) - 1
  let c := fun f => toll a R j f i
  have b : ∑ f : Loc n m, ((2*(m:ℝ)/3)*(∑ k, g (Function.update f i k)) - (m:ℝ)^2/9) ≤
      ∑ f : Loc n m, 2*∑ k, c (Function.update f i k) :=
    sum_le_sum fun f _ => single a out R j f i hs
  rw [sum_sub_distrib,← mul_sum,swap,← mul_sum,swap] at b
  simp only [sum_const,nsmul_eq_mul] at b
  change (∑ f, ((2*(m:ℝ)/3)*g f - (m:ℝ)/9)) ≤ 2*∑ f, c f
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<m by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))
  linarith only [b]

theorem ledger [NeZero m] (a : RuleB n) (out : Hist n → ℝ) (R : ℕ) (j : Fin m ↪ Fin n)
    (hs : s < 1/(m:ℝ)) :
    ∑ f, ∑ i, charge m (win a out s R (holes j f)) (win a out s R (filled j f i)) ≤
      ∑ f, 2*(Reads a R (holes j f):ℝ) := by
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => row a out R j i hs)).trans
  rw [← mul_sum,sum_comm,← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun f _ => total a R j f) (by norm_num)

theorem payment (m : ℕ) (X Y : Ω → ℝ) (hX : Integrable X μ) (hY : Integrable Y μ)
    (a : 2/3 ≤ ∫ w, X w ∂μ) (b : 2/3 ≤ ∫ w, Y w ∂μ) :
    Integrable (fun w => charge m (X w) (Y w)) μ ∧
    (m:ℝ)/9 ≤ ∫ w, charge m (X w) (Y w) ∂μ := by
  have i : Integrable (fun w => X w + Y w) μ := hX.add hY
  have j : Integrable (fun w => X w+Y w-1) μ := i.sub (integrable_const (1:ℝ))
  have e := j.const_mul (2*(m:ℝ)/3)
  refine ⟨e.sub (integrable_const _),?_⟩
  unfold charge
  rw [integral_sub e (integrable_const _),integral_const_mul,
    integral_sub i (integrable_const _),integral_add hX hY]
  simp only [integral_const,probReal_univ,one_smul]
  linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg m),mul_le_mul_of_nonneg_left b (Nat.cast_nonneg m)]

theorem hidden [NeZero m] (j : Fin m ↪ Fin n) (hs : s < 1/(m:ℝ)) (h : Estimator n μ s Q) :
    (n:ℝ)*m/18 ≤ Q := by
  obtain ⟨ask,out,k,ok⟩ := h
  let F (A : Board n) (w : Ω) := win (ask w) (out w) s (k w) A
  have success (A : Board n) :
      Integrable (F A) μ ∧ (2/3:ℝ) ≤ ∫ w, F A w ∂μ := by
    obtain ⟨_,_,mh,m⟩ := ok A
    let E := {w | |out w (history (ask w) (k w) A)-value A| ≤ s/2}
    have eq : F A = E.indicator (fun _ => (1:ℝ)) := rfl
    rw [eq]
    exact ⟨(integrable_const _).indicator mh,m.trans_eq (integral_indicator_one mh).symm⟩
  let X := fun f i w => charge m (F (holes j f) w) (F (filled j f i) w)
  let C := fun f w => (Reads (ask w) (k w) (holes j f):ℝ)
  have paid (f : Loc n m) (i : Fin n) : Integrable (X f i) μ ∧ (m:ℝ)/9 ≤ ∫ w, X f i w ∂μ :=
    payment m _ _ (success _).1 (success _).1 (success _).2 (success _).2
  have xi (f : Loc n m) (i : Fin n) (_ : i ∈ univ) := (paid f i).1
  have yi (f : Loc n m) (_ : f ∈ univ) := integrable_finsetSum univ (xi f)
  have ci (f : Loc n m) : Integrable (C f) μ := (ok _).1
  have zi (f : Loc n m) (_ : f ∈ univ) := (ci f).const_mul (2:ℝ)
  have e : (∫ w, ∑ f, ∑ i, X f i w ∂μ) ≤ ∫ w, ∑ f, 2*C f w ∂μ :=
    integral_mono (integrable_finsetSum _ yi) (integrable_finsetSum _ zi)
      (fun w => ledger (ask w) (out w) (k w) j hs)
  rw [integral_finsetSum _ yi,integral_finsetSum _ zi] at e
  have one (f : Loc n m) : (n:ℝ)*(m/9) ≤ ∫ w, ∑ i, X f i w ∂μ := by
    rw [integral_finsetSum _ (xi f)]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => (paid f i).2)
  have two (f : Loc n m) : (∫ w, 2*C f w ∂μ) ≤ 2*Q := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ok (holes j f)).2.1 (by norm_num)
  have r := (sum_le_sum (s:=univ) (fun f _ => one f)).trans
    (e.trans (sum_le_sum (fun f _ => two f)))
  simp only [sum_const,nsmul_eq_mul] at r
  have p : 0 < ((univ : Finset (Loc n m)).card:ℝ) := by positivity
  linarith [le_of_mul_le_mul_left r p]

#print axioms row
#print axioms ledger
#print axioms payment
#print axioms hidden
end
end Matched.Rare

