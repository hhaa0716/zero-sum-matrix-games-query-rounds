import GapEndWeights

/-! Product potential for two asymmetric learning rates. Positive and
negative multipliers are balanced at 1+t and 1-t. -/
namespace Paper01.GapEnd
noncomputable section
open Finset

private theorem chord {k u : ℝ} (hk : 0 < k) (hl : 0 ≤ u) (hu : u ≤ 1) :
    Real.exp (Real.log k*u) ≤ 1 + (k-1)*u := by
  have hh : Real.exp ((1-u)*0 + u*Real.log k) ≤ (1-u)*Real.exp 0 + u*Real.exp (Real.log k) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) hl (by ring)
  simp only [mul_zero,zero_add,Real.exp_zero,mul_one,Real.exp_log hk] at hh
  rw [mul_comm (Real.log k) u]
  linarith only [hh]

private theorem aff {I : Type*} [Fintype I] (p f : I → ℝ) (hp : ∑ i,p i=1) (b : ℝ) :
    ∑ i,p i*(1+b*f i) = 1+b*(∑ i,p i*f i) := by
  calc
    _ = (∑ i,p i)+b*(∑ i,p i*f i) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hp]

private theorem transpose {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (A : I → J → ℝ) :
    ∑ j,q j*(∑ i,p i * A i j) = ∑ i,p i*(∑ j,q j*A i j) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem factor {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q f : J → ℝ) (g : I → ℝ) (K : ℝ) :
    ∑ i,p i*(∑ j,q j*(K*f j*g i)) =
      K*(∑ j,q j*f j)*(∑ i,p i*g i) := by
  calc
    _ = ∑ i,p i*((K*g i)*(∑ j,q j*f j)) := by
      refine sum_congr rfl (fun i _ => congrArg (p i * ·) ?_)
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring

theorem step_phi [NeZero n] (A : Board n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (h : Hist n) :
    step A t h (phi A t) ≤ phi A t h := by
  let p := rowP A t h
  let q := colP A t h
  let f := fun j : Fin n => ∑ i,p i*Real.exp (Real.log (1-t)*A i j)
  let g := fun i : Fin n => ∑ j,q j*Real.exp (Real.log (1+t)*A i j)
  let μ := ∑ i,p i*(∑ j,q j*A i j)
  have wp := ws_pos A t h
  have zp := zs_pos A t h
  have hp (i) : 0 < p i := rowP_pos A t h i
  have hq (j) : 0 < q j := colP_pos A t h j
  have fw (i j : Fin n) : ws A t ((i,j)::h) = ws A t h *f j := by
    change ∑ k,w A t ((i,j)::h) k = _ * ∑ k,_
    rw [mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [w_cons, p, rowP]
    field_simp
  have gz (i j : Fin n) : zs A t ((i,j)::h) = zs A t h *g i := by
    change ∑ k,z A t ((i,j)::h) k = _ * ∑ k,_
    rw [mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [z_cons,q,colP]
    field_simp
  have changePhi (i j : Fin n) : phi A t ((i,j)::h) = phi A t h*f j*g i := by
    rw [phi, fw, gz, phi]; ring
  have ff (j) : f j ≤ 1+(-t)*(∑ i,p i*A i j) := by
    rw [← aff p (fun i => A i j) (rowP_sum A t h)]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    have hh := chord (k:=1-t) (by linarith) (hA i j).1 (hA i j).2
    linarith only [hh]
  have gg (i) : g i ≤ 1+t*(∑ j,q j*A i j) := by
    rw [← aff q (A i) (colP_sum A t h)]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hq j).le
    have hh := chord (k:=1+t) (by linarith) (hA i j).1 (hA i j).2
    linarith only [hh]
  have hF : ∑ j,q j*f j ≤ 1+(-t)*μ := by
    have h₁ := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (ff j) (hq j).le
    rwa [aff _ _ (colP_sum A t h), transpose p q A] at h₁
  have hG : ∑ i,p i*g i ≤ 1+t*μ := by
    have h₁ := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (gg i) (hp i).le
    rwa [aff _ _ (rowP_sum A t h)] at h₁
  have fpos : 0 ≤ ∑ j,q j*f j := sum_nonneg fun j _ => mul_nonneg (hq j).le
    (sum_nonneg fun i _ => mul_nonneg (hp i).le (Real.exp_pos _).le)
  have gpos : 0 ≤ ∑ i,p i*g i := sum_nonneg fun i _ => mul_nonneg (hp i).le
    (sum_nonneg fun j _ => mul_nonneg (hq j).le (Real.exp_pos _).le)
  have hh := mul_le_mul hF hG gpos (fpos.trans hF)
  have unit : (∑ j,q j*f j)*(∑ i,p i*g i) ≤ 1 := by
    apply hh.trans
    nlinarith only [sq_nonneg (t*μ)]
  unfold step
  simp_rw [changePhi]
  rw [factor, mul_assoc]
  dsimp only [p,q,phi] at unit ⊢
  exact (mul_le_mul_of_nonneg_left unit (mul_nonneg wp.le zp.le)).trans_eq (mul_one _)

theorem ev_phi [NeZero n] (A : Board n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (T : ℕ) (h : Hist n) :
    ev A t T h (phi A t) ≤ phi A t h := by
  induction T generalizing h with
  | zero => rfl
  | succ T ih =>
    apply (le_trans ?_ (step_phi A ht ht' hA h))
    simp only [ev, step]
    apply sum_le_sum
    exact fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _) (colP_pos A t h j).le)
      (rowP_pos A t h i).le

#print axioms step_phi
#print axioms ev_phi
end
end Paper01.GapEnd
