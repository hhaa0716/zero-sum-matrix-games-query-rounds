import H8Cross

namespace Matched.Rare
open Paper01 Paper01.PathCollision Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {m n : ℕ} {s Q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def toll (a : RuleB n) (R : ℕ) (j : Fin m ↪ Fin n) (f : Loc n m) (i : Fin n) :=
  ∑ l, flag (mark a R (holes j f) (i,j l))

theorem total (a : RuleB n) (R : ℕ) (j : Fin m ↪ Fin n) (f : Loc n m) :
    ∑ i, toll a R j f i ≤ (Reads a R (holes j f):ℝ) := by
  let e : Fin n × Fin m → Cell n := fun t => (t.1,j t.2)
  have inj : Function.Injective e := by
    intro v w h
    exact Prod.ext (congrArg (fun c : Cell n => c.1) h) (j.injective (congrArg (fun c : Cell n => c.2) h))
  let S := addresses (history a R (holes j f))
  have cmp : (univ.filter (fun t => e t ∈ S)).card ≤ S.card :=
    card_le_card_of_injOn e (by intro t ht;exact (mem_filter.mp ht).2) inj.injOn
  unfold toll
  rw [← Fintype.sum_prod_type' (fun i l => flag (mark a R (holes j f) (i,j l)))]
  change (∑ t, flag (e t ∈ S)) ≤ (S.card:ℝ)
  apply le_trans _ (Nat.cast_le.mpr cmp)
  have eq (t : Fin n × Fin m) : flag (e t ∈ S) = if e t ∈ S then 1 else 0 := by
    by_cases x : e t ∈ S <;> simp [flag,x]
  simp only [eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_refl]

theorem swap (i : Fin n) (F : Loc n m → ℝ) :
    ∑ f : Loc n m, ∑ k, F (Function.update f i k) = (m:ℝ)*∑ f, F f := by
  let τ : Loc n m × Fin m → Loc n m × Fin m := fun t => (Function.update t.1 i t.2,t.1 i)
  have hh : Function.Involutive τ := by
    intro t
    simp [τ]
  have e := Equiv.sum_comp (hh.toPerm) (fun t => F t.1)
  change ∑ t : Loc n m × Fin m, F (Function.update t.1 i t.2) = ∑ t : Loc n m × Fin m, F t.1 at e
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] using e

theorem single [NeZero m] (a : RuleB n) (out : Hist n → ℝ) (R : ℕ)
    (j : Fin m ↪ Fin n) (f : Loc n m) (i : Fin n) (hs : s < 1/(m:ℝ)) :
    let g := fun y => win a out s R (holes j y) + win a out s R (filled j y i) - 1
    (2*(m:ℝ)/3)*(∑ k, g (Function.update f i k)) - m^2/9 ≤
      2*∑ k, toll a R j (Function.update f i k) i := by
  let u := fun k => Function.update f i k
  let A := fun k => holes j (u k)
  let C := filled j f i
  have eq (k : Fin m) : filled j (u k) i = C := by
    funext c
    by_cases e : c.1=i <;> simp [C,filled,e,u,holes]
  let b := fun k => win a out s R (A k)+win a out s R C-1
  let c := fun k l => flag (mark a R (A k) (i,j l))
  have cross (k l : Fin m) : max (b k) 0 * max (b l) 0 ≤ c k l + c l k := by
    have lo (x y : Fin m) : 0 ≤ c x y := flag_nn _
    have one (x : Fin m) : max (b x) 0 ≤ 1 := by
      unfold b win flag
      split_ifs <;> norm_num
    have z := mul_le_mul (one k) (one l) (le_max_right _ _) zero_le_one
    by_cases h : mark a R (A k) (i,j l)
    · have y : c k l=1 := flag_yes h
      linarith [lo l k]
    by_cases r : mark a R (A l) (i,j k)
    · have y : c l k=1 := flag_yes r
      linarith [lo k l]
    have p : b k ≤ 0 := by
      have t : history a R (A k) = history a R C := (avoid a R j f i k l h r).1
      have v : value (A k) ≤ 1-1/(m:ℝ) := mild j (u k)
      have v' : 1 ≤ value C := strong j f i
      unfold b win flag
      rw [t]
      split_ifs <;> linarith [le_abs_self (out (history a R C)-value (A k)),
        neg_le_abs (out (history a R C)-value C)]
    rw [max_eq_right p,zero_mul]
    exact add_nonneg (lo _ _) (lo _ _)
  have q := sum_le_sum (s:=univ) (fun k _ => sum_le_sum (s:=univ) (fun l _ => cross k l))
  simp only [← mul_sum,← sum_mul,sum_add_distrib] at q
  rw [sum_comm (f:=fun k l => c l k)] at q
  have z : ∑ k, b k ≤ ∑ k, max (b k) 0 := sum_le_sum fun k _ => le_max_left _ _
  dsimp only
  simp only [show ∀ k, filled j (Function.update f i k) i = C from eq]
  change 2*(m:ℝ)/3 * (∑ k, b k) - (m:ℝ)^2/9 ≤ 2*∑ k, ∑ l, c k l
  linarith only [q,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg m),
    sq_nonneg ((∑ k, max (b k) 0) - (m:ℝ)/3)]

#print axioms total
#print axioms swap
#print axioms single
end
end Matched.Rare

