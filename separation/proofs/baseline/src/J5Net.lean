import Edge2Counts
import V2Tail

namespace J5Net
open Real Finset Edge2
open scoped Classical
noncomputable section
variable {n l : ℕ} {s d : ℝ} {P : Fin n → Prop}

def score (P : Fin n → Prop) (d : ℝ) (y : Vec n) (B : Board n n) (i : Fin n) :=
  if P i then 1/96 - flag (d ≤ pay y (B i)) else 0
def event (P : Fin n → Prop) (d : ℝ) (M : Sym (Fin n) l) (B : Board n n) :=
  Dist (freq M) ∧ 0 ≤ ∑ i, score P d (freq M) B i

theorem witness (hl : 0 < l) (hs : 0 < s) (hscale : 96 ≤ (l:ℝ)*s^2)
    {y : Vec n} (hy : Dist y) (B : Board n n)
    (fit : ∀ i, pay y (B i) ≤ d-s) (P : Fin n → Prop) :
    ∃ M : Sym (Fin n) l, event P d M B := by
  let W := iid l y
  have wd : Dist W := iidDist l hy
  have exp1 (i : Fin n) : E W (fun z => flag (d ≤ pay (freq (bag z)) (B i))) ≤ 1/96 := by
    let f (j : Fin n) := bit (B i j)
    have hf (j : Fin n) : 0 ≤ f j ∧ f j ≤ 1 := by unfold f bit;split <;> norm_num
    apply le_trans _ ((cheb hy hl hs f hf).trans
      ((div_le_iff₀ (by positivity)).mpr (by linarith) : 1/((l:ℝ)*s^2) ≤ 1/96))
    apply wd.mono
    intro z
    rw [← empirical]
    change _ ≤ flag (s ≤ |pay (freq (bag z)) (B i)-pay y (B i)|)
    by_cases a : d ≤ pay (freq (bag z)) (B i)
    · have h : s ≤ |pay (freq (bag z)) (B i)-pay y (B i)| :=
        le_trans (by linarith [fit i]) (le_abs_self _)
      rw [flag_yes a,flag_yes h]
    rw [flag_no a];exact flag_nn _
  let g (z : Fin l → Fin n) := ∑ i, score P d (freq (bag z)) B i
  have non : 0 ≤ E W g := by
    unfold g
    rw [E_sum W univ (fun i z => score P d (freq (bag z)) B i)]
    apply sum_nonneg
    intro i _
    by_cases h : P i
    · simp only [score,if_pos h,E_sub,wd.const]
      exact sub_nonneg.mpr (exp1 i)
    · simp only [score,if_neg h,wd.const,le_refl]
  by_contra! no
  have neg (z : Fin l → Fin n) : g z < 0 :=
    lt_of_not_ge (fun h => no (bag z) ⟨empiricalDist hl z,h⟩)
  have ex : ∃ z, 0 < W z := by
    by_contra! none
    linarith [wd.2,sum_nonpos (s:=univ) (fun i _ => none i)]
  obtain ⟨z,hz⟩ := ex
  exact not_lt_of_ge non (sum_neg' (fun a _ => mul_nonpos_of_nonneg_of_nonpos
    (wd.1 a) (neg a).le) ⟨z,mem_univ _,mul_neg_of_pos_of_neg hz (neg z)⟩)

theorem chance {r y : Vec n} (hy : Dist y) (hr : ∀ j, Regular (r j))
    (hd : ∀ j, d ≤ r j) :
    1/24 ≤ E (bits r) (fun x => flag (d ≤ pay y x)) := by
  have h : d ≤ mean r y := by
    have h := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (hd j) (hy.1 j))
    rw [← sum_mul,hy.2,one_mul] at h
    exact h
  refine (bothSides hr y).1.trans ((bitsDist (fun j => (hr j).valid)).mono ?_)
  intro x
  by_cases e : mean r y ≤ pay y x
  · rw [flag_yes e,flag_yes (h.trans e)]
  rw [flag_no e];exact flag_nn _

theorem line {r y : Vec n} (hy : Dist y) (hr : ∀ j, Valid (r j))
    (Q : Prop) (active : Q → ∀ j, Regular (r j) ∧ d ≤ r j) :
    E (bits r) (fun x => exp (if Q then 1/96 - flag (d ≤ pay y x) else 0)) ≤
      Matched.tilt (1/4) Q := by
  have h := bitsDist hr
  by_cases e : Q
  · have u := oneLaplace h (fun x => d ≤ pay y x)
      (chance hy (fun j => (active e j).1) (fun j => (active e j).2)) (by norm_num)
    simp only [if_pos e,sub_eq_add_neg,exp_add,E_scale,Matched.tilt]
    exact (mul_le_mul_of_nonneg_left u (exp_pos _).le).trans (by
      rw [← exp_add];apply exp_le_exp.mpr;norm_num)
  · simp only [if_neg e,exp_zero,h.const,Matched.tilt,le_refl]

theorem union {R : Fin n → Vec n} (hv : ∀ i j, Valid (R i j))
    (active : ∀ i, P i → ∀ j, Regular (R i j) ∧ d ≤ R i j)
    (M : Sym (Fin n) l) :
    E (product (fun i => bits (R i))) (fun B => flag (event P d M B)) ≤
      ∏ i, Matched.tilt (1/4) (P i) := by
  have dp : Dist (product (fun i => bits (R i))) := productDist (fun i => bitsDist (hv i))
  by_cases good : Dist (freq M)
  · let g (i : Fin n) (x : Row n) :=
      exp (if P i then 1/96 - flag (d ≤ pay (freq M) x) else 0)
    have pt (B : Board n n) : flag (event P d M B) ≤ product g B := by
      unfold product g
      rw [←exp_sum]
      by_cases e : event P d M B
      · rw [flag_yes e];exact one_le_exp_iff.mpr e.2
      rw [flag_no e];exact (exp_pos _).le
    refine (dp.mono pt).trans ?_
    rw [productE]
    exact prod_le_prod (fun i _ => (bitsDist (hv i)).nn (fun _ => (exp_pos _).le))
      (fun i _ => line good (hv i) (P i) (active i))
  · have f (B : Board n n) : flag (event P d M B) = 0 := flag_no (fun h => good h.1)
    simp only [f,dp.const]
    apply prod_nonneg
    intro i _
    unfold Matched.tilt;split <;> positivity

#print axioms witness
#print axioms union
end
end J5Net