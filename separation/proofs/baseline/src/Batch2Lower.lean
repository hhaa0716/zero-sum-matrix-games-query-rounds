import Batch2Prefix

/-! Matching lower bound with explicit constant 1/512. For a randomized
learner z denotes its marginal expected play on each deterministic past. -/
namespace Batch2.Lower
open Finset Real
open scoped Classical
noncomputable section

theorem scale {n T : ℕ} (hnt : T ≤ n) (hl : 128 ≤ T) :
    ∃ d : ℕ, ∃ h : ℝ, d ≤ T ∧ 0 ≤ h ∧ h ≤ 1 ∧
      (∀ t : ℕ, t ≤ d → ((d:ℝ)+2)*(exp (t*h^2)/n) ≤ 1/4) ∧
      min (T:ℝ) (resolution n T)/512 ≤ (d:ℝ)*(h/4) := by
  let d := T/64
  let h := min (T:ℝ) (resolution n T) / T
  have tp : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have tn : (T:ℝ) ≤ n := by exact_mod_cast hnt
  have np : (0:ℝ)<n := tp.trans_le tn
  have h0 : 0 ≤ h := by unfold h resolution;positivity
  have h1 : h ≤ 1 := by unfold h;rw [div_le_iff₀ tp,one_mul];exact min_le_left .. 
  have hT : h*T = min (T:ℝ) (resolution n T) := div_mul_cancel₀ _ tp.ne'
  have large : (T:ℝ) ≤ 128*d := by exact_mod_cast (show T ≤ 128*d by unfold d;omega)
  have low : 12*((d:ℝ)+2) ≤ T := by exact_mod_cast (show 12*(d+2) ≤ T by unfold d;omega)
  have lg := Real.log_nonneg ((one_le_div tp).mpr tn)
  have sq : (T:ℝ)*h^2 ≤ 1+log ((n:ℝ)/T) := by
    have a := pow_le_pow_left₀ (mul_nonneg h0 tp.le)
      (hT.le.trans (min_le_right _ _)) 2
    rw [resolution,Real.sq_sqrt (by positivity)] at a
    apply le_of_mul_le_mul_left _ tp
    nlinarith only [a]
  refine ⟨d,h,by omega,h0,h1,?_,?_⟩
  · intro t ht
    have de : (t:ℝ) ≤ T := by exact_mod_cast (show t ≤ T by unfold d at ht;omega)
    have up := (mul_le_mul_of_nonneg_right de (sq_nonneg h)).trans sq
    have e := Real.exp_monotone up
    rw [Real.exp_add,Real.exp_log (by positivity)] at e
    have top : exp (t*h^2) ≤ 3*((n:ℝ)/T) :=
      e.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity))
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right top np.le)
      (show 0 ≤ (d:ℝ)+2 by positivity)).trans
    field_simp
    nlinarith
  · rw [← hT]
    nlinarith [mul_le_mul_of_nonneg_left large h0]

variable {I : Type} [Fintype I] [Nonempty I] {T : ℕ} [NeZero T]
variable {z : Fin T → Online.Stream I T → I → ℝ}

theorem first_move (hz : Rule z) (hn : 2 ≤ Fintype.card I) :
    ∃ V : Online.Stream I T, (∀ t i, V t i ∈ Set.Icc (0:ℝ) 1) ∧
      1/2 ≤ T*(restricted V).w - ∑ t, E (z t V) (V t) := by
  let q := z 0 0
  have hq : Prob q := hz.valid _ _
  have ex : ∃ i, q i ≤ 1/2 := by
    by_contra! high
    have a := sum_lt_sum_of_nonempty (univ_nonempty (α:=I)) (fun i _ => high i)
    rw [sum_const,card_univ,nsmul_eq_mul,hq.2] at a
    linarith [show (2:ℝ) ≤ Fintype.card I by exact_mod_cast hn]
  obtain ⟨i,hi⟩ := ex
  let V : Online.Stream I T := fun t => if t=0 then Pi.single i 1 else fun _ => 1
  have unit (t : Fin T) (j : I) : V t j ∈ Set.Icc (0:ℝ) 1 := by
    unfold V
    split
    · simp [Pi.single_apply];split <;> simp
    · simp
  have one (t : Fin T) : V t i = 1 := by unfold V;split <;> simp
  obtain ⟨t,ht⟩ := (restricted V).opt (single_mem_stdSimplex ℝ i)
  have hw : 1 ≤ (restricted V).w := by simpa [E,Pi.single_apply,one] using ht
  have zero : z 0 V = q := hz.past 0 V 0 (fun j e => False.elim (not_lt_of_ge (Fin.zero_le j) e))
  have step (t : Fin T) : E (z t V) (V t) = 1 - (if t=0 then 1-q i else 0) := by
    by_cases e : t=0
    · subst t;rw [zero]
      simp [V,E,Pi.single_apply]
    · rw [show V t = fun _ => 1 by simp [V,e],E_const (hz.valid _ _),if_neg e,sub_zero]
  refine ⟨V,unit,?_⟩
  simp only [step,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,if_true]
  nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg T)]

theorem maxlower (hz : Rule z) (hn : 2 ≤ Fintype.card I) (hnt : T ≤ Fintype.card I) :
    ∃ V : Online.Stream I T, (∀ t i, V t i ∈ Set.Icc (0:ℝ) 1) ∧
      min (T:ℝ) (resolution (Fintype.card I) T)/512 ≤
        T*(restricted V).w - ∑ t, E (z t V) (V t) := by
  by_cases hl : 128 ≤ T
  · obtain ⟨d,h,hd,h0,h1,small,b⟩ := scale hnt hl
    obtain ⟨V,u,e⟩ := gap_prefix hz hd h0 h1 small
    exact ⟨V,u,b.trans e⟩
  · obtain ⟨V,u,e⟩ := first_move hz hn
    refine ⟨V,u,le_trans ?_ e⟩
    have a : (T:ℝ) < 128 := by exact_mod_cast lt_of_not_ge hl
    linarith [min_le_left (T:ℝ) (resolution (Fintype.card I) T)]

#print axioms scale
#print axioms first_move
#print axioms maxlower
end
end Batch2.Lower

