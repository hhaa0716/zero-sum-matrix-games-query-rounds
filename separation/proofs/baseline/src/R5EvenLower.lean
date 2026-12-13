import R5EvenZero

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}
open Filter
universe u

open FrontEncoding
variable {hK : 0<K}
include hK

theorem all_strict {F : Partition K} (good : Balanced F) (hK2 : 2 ≤ K) (hh : 0<h) (hL : 0<L) (ha : a<1/(L:ℝ))
    (hs : K*s < 1/(2*(h:ℝ)*((h:ℝ)*L+1)))
    (family : Loose.{u} F a s R) : h*L<R := by
  by_contra! hr
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨price,budget,fam⟩ := family
  let P := FrontPay.count h l
  let d := width K h P
  let D := (K+1)*((h*(l+1)+1)*d)
  have pp : 0 < P := by unfold P FrontPay.count; positivity
  have dp : 0 < d := by unfold d width; positivity
  have dP : 0 < D := by unfold D; positivity
  have low := FrontBudget.eventual_collision D (l+1) dP hL a ha price budget (1/8) (by norm_num)
  have tail := FrontBudget.eventual_mass (l+1) hL (FrontSearchCore.mass h (l+1) (K*s)) (1/8)
    (FrontSearchCore.mass_pos h (l+1) hh (K*s) hs) (by norm_num)
  have large : Tendsto (fun m : ℕ => D*m^(l+1)) atTop atTop := by
    apply tendsto_atTop_mono (g := fun m : ℕ => D*m^(l+1)) _ tendsto_id
    intro m
    exact (Nat.le_self_pow hL.ne' m).trans (by simpa using Nat.mul_le_mul_right (m^(l+1)) dP)
  obtain ⟨m,small,tiny,solve,hm⟩ := (low.and (tail.and ((large.eventually fam).and
    (eventually_ge_atTop (2:ℕ))))).exists
  let : NeZero m := ⟨by omega⟩
  let n := D*m^(l+1)
  let N := dimension h l m
  have np : 0<N := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega : 0 < m))
  have size : n=(K+1)*(N*d) := by unfold n D N dimension;ac_rfl
  have bp := Nat.mul_pos np dp
  have nk : K+N*d ≤ n := by
    rw [size,add_mul,one_mul]
    exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left K bp) _
  have nc : N*d ≤ n/K := by
    rw [Nat.le_div_iff_mul_le hK,size,mul_comm (N*d)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ K)
  have kn : K ≤ n := by omega
  let : NeZero (N*d) := ⟨bp.ne'⟩
  obtain ⟨b,_⟩ := arrange_any (J:=Fin (N*d)) good hK kn (by simpa) (by simpa)
  obtain ⟨Ω,msp,μ,prob,alg⟩ := solve kn
  let := msp
  let := prob
  obtain ⟨A,prom,hardA⟩ := hard hh hm hK2 hr (by simpa using hs) b
  have v := necessary A prom hardA alg
  let c := (⌈12*price n⌉₊:ℝ)
  have order : c * (1/((m:ℝ)^(l+1)*m)) ≤ 2*c/((m:ℝ)^(l+1)*m) := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold c
    linarith only [Nat.cast_nonneg (α:=ℝ) ⌈12*price n⌉₊]
  linarith only [v,order.trans_lt small,tiny]

theorem all_public_lower {F : Partition K} (good : Balanced F) {s0 : ℝ} (hK2 : 2 ≤ K) (hu : 1/(K:ℝ)+s0<1/2)
    (ha : a<1) (hs : 0<s) (hs0 : s ≤ s0)
    (family : Loose.{u} F a s R) :
    1/(24*K*√(s*max a s)) < (R:ℝ) := by
  have kp : 0<(K:ℝ) := by exact_mod_cast hK
  have k1 : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  let x := (K:ℝ)*s
  have xp : 0<x := mul_pos kp hs
  have sp : 0 < s*max a s := mul_pos hs (hs.trans_le (le_max_right ..))
  have cmp : K*s ≤ (K:ℝ)*√(s*max a s) := by
    apply mul_le_mul_of_nonneg_left _ kp.le
    apply (Real.le_sqrt hs.le sp.le).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) hs.le
  have pos : 0 < R := all_positive (hK:=hK) good (hs.trans_le hs0) hu hs0 family
  by_cases xs : x ≤ 1/8
  · have h : 1/(24*√(x*max a x)) < (R:ℝ) := by
      by_cases small : a ≤ 1/8
      · have u := FrontGeneral.batch_lower xp (max_le small xs) R
          (fun h L hh hL he hf => all_strict (hK:=hK) good hK2 hh (by omega) he hf family)
        have rp : 0 < √(x*max a x) := Real.sqrt_pos.mpr (mul_pos xp (xp.trans_le (le_max_right ..)))
        exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by linarith : 12*√(x*max a x) ≤ 24*√(x*max a x))) u
      obtain ⟨h,hh,prec,bound⟩ := FrontSingleLayer.parameters xp xs
      have lim := all_strict (hK:=hK) good hK2 hh (by decide : 0<1) (by simpa using ha) (by simpa using prec) family
      have greater : (h:ℝ) < R := by exact_mod_cast (show h<R by simpa using lim)
      exact (FrontSingleLayer.comparison (le_of_not_ge small) xp).trans_lt (bound.trans_lt greater)
    have scale : max a x ≤ K*max a s := by
      have b := mul_le_mul_of_nonneg_right k1 (hs.le.trans (le_max_right a s))
      exact max_le (by linarith [le_max_left a s]) (mul_le_mul_of_nonneg_left (le_max_right ..) kp.le)
    have rt : √(x*max a x) ≤ K*√(s*max a s) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt sp.le]
      have e := mul_le_mul_of_nonneg_left scale xp.le
      unfold x at *
      linarith only [e]
    refine lt_of_le_of_lt ?_ h
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos xp (xp.trans_le (le_max_right ..))))
    linarith
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast pos
  apply lt_of_lt_of_le _ h1
  rw [div_lt_iff₀ (by positivity)]
  unfold x at xs
  linarith


#print axioms all_strict
#print axioms all_public_lower

end
end PublicRounds

