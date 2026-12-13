import V2Converse
namespace Matched
open Finset Paper01 Paper01.FirstReadNormalForm Paper01.ValueQueryModel
open Paper01.Upper.IntervalSolver MeasureTheory
open scoped Classical
noncomputable section
variable {n R : ℕ} {s Q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem same (ask : RuleB n) (R : ℕ) (A B : Board n)
    (h : Knows (addresses (history ask R A)) A B) :
    history ask R A = history ask R B := by
  induction R with
  | zero => rfl
  | succ k ih =>
    let tr := history ask k A
    change Knows (addresses (extendH tr (ask k tr) A)) A B at h
    rw [addrExtend] at h
    have e := ih (fun c hc => h c (mem_union_left _ hc))
    change extendH tr (ask k tr) A = extendH (history ask k B) (ask k (history ask k B)) B
    rw [← e]
    exact extendAgree tr _ h

def blank (n : ℕ) : Board n := fun _ => false
def planted (i : Fin n) : Board n := fun c => decide (c.1 = i)
def pureRow (i : Fin n) : Mix (Fin n) :=
  ⟨fun j => if j=i then 1 else 0,fun j => by dsimp only; split <;> norm_num,by simp⟩

theorem blankValue [NeZero n] : value (blank n) ≤ 0 := by
  apply (bounds_value (y:=pureRow 0) (bounds01 _ (pureRow 0)).1 ?_).2
  intro i
  simp [mean,table,blank,val]

theorem plantedValue (i : Fin n) : 1 ≤ value (planted i) := by
  apply (bounds_value (x:=pureRow i) ?_ (bounds01 _ (pureRow i)).2).1
  intro j
  simp [mean,table,planted,val,pureRow]

def win (ask : RuleB n) (out : Hist n → ℝ) (s : ℝ) (R : ℕ) (A : Board n) :=
  flag (|out (history ask R A)-value A| ≤ s/2)

theorem couple [NeZero n] (ask : RuleB n) (out : Hist n → ℝ) (R : ℕ) (hs : s < 1) :
    n * win ask out s R (blank n) + (∑ i, win ask out s R (planted i)) ≤
    (n:ℝ) + Reads ask R (blank n) := by
  let T := addresses (history ask R (blank n))
  let I := T.image Prod.fst
  have step (i : Fin n) :
      win ask out s R (blank n) + win ask out s R (planted i) ≤ 1 + flag (i ∈ I) := by
    by_cases hi : i ∈ I
    · rw [flag_yes hi];unfold win flag;split_ifs <;> norm_num
    have he : history ask R (blank n) = history ask R (planted i) := by
      apply same
      intro c hc
      have h : c.1 ≠ i := fun e => hi (mem_image.mpr ⟨c,hc,e⟩)
      simp [blank,planted,h]
    rw [flag_no hi]
    unfold win flag
    rw [← he]
    have x := le_abs_self (out (history ask R (blank n)) - value (blank n))
    have y := neg_le_abs (out (history ask R (blank n)) - value (planted i))
    split_ifs <;> linarith [blankValue (n:=n),plantedValue i]
  have h := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [sum_add_distrib,sum_add_distrib] at h
  have hcard : ∑ i, flag (i ∈ I) = (I.card:ℝ) := by
    calc
      _ = (∑ i, if i ∈ I then (1:ℝ) else 0) := by
        apply sum_congr rfl; intro i _;by_cases e : i ∈ I <;> simp [flag,e]
      _ = _ := by rw [← sum_filter]; simp
  rw [hcard] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact h.trans (add_le_add le_rfl (Nat.cast_le.mpr card_image_le))

theorem linear [NeZero n] (hs : s < 1)
    (alg : Estimator n μ s Q) : (n:ℝ)/3 ≤ Q := by
  obtain ⟨ask,out,k,ok⟩ := alg
  let F (A : Board n) (w : Ω) := win (ask w) (out w) s (k w) A
  have success (A : Board n) :
      Integrable (F A) μ ∧ (2/3:ℝ) ≤ ∫ w, F A w ∂μ := by
    obtain ⟨_,_,mh,m⟩ := ok A
    let E := {w | |out w (history (ask w) (k w) A)-value A| ≤ s/2}
    have eq : F A = E.indicator (fun _ => (1:ℝ)) := rfl
    rw [eq]
    exact ⟨(integrable_const _).indicator mh,m.trans_eq (integral_indicator_one mh).symm⟩
  let cost := fun w => (Reads (ask w) (k w) (blank n):ℝ)
  obtain ⟨ic,c,_⟩ := ok (blank n)
  have hc : Integrable cost μ := ic
  have cq : (∫ w, cost w ∂μ) ≤ Q := c
  have j (i : Fin n) (_ : i ∈ univ) := (success (planted i)).1
  have h : (∫ w, (n:ℝ)*F (blank n) w + ∑ i, F (planted i) w ∂μ) ≤
      ∫ w, (n:ℝ)+cost w ∂μ :=
    integral_mono (((success (blank n)).1.const_mul _).add (integrable_finsetSum _ j))
      ((integrable_const _).add hc) (fun w => couple (ask w) (out w) (k w) hs)
  rw [integral_add ((success (blank n)).1.const_mul _) (integrable_finsetSum _ j),
    integral_const_mul,integral_finsetSum _ j,integral_add (integrable_const _) hc] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have he := sum_le_sum (s:=univ) (fun i _ => (success (planted i)).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith only [h,cq,he,mul_le_mul_of_nonneg_left (success (blank n)).2
    (show 0 ≤ (n:ℝ) by positivity)]

#print axioms couple
#print axioms linear
end
end Matched

