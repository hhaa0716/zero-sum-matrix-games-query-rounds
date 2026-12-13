import VSepBase

namespace Matched.Center
open Finset Real Posterior
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {n l : ℕ} {s θ r t : ℝ}

theorem sepMean (n : ℕ) (p : Law ι) (g : ι → ℝ) :
    (Law.joint (fun _ : Fin n => p)).E (fun z => ∑ i, g (z i)) =
      n*p.E g := by
  have one (i : Fin n) :
      (Law.joint (fun _ : Fin n => p)).E (fun z => g (z i)) = p.E g := by
    rw [Law.fresh _ i]
    simp only [Function.update_self,Law.const]
  rw [Law.sumE (Law.joint (fun _ : Fin n => p)) (fun (i : Fin n) z => g (z i))]
  simp only [one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem sepMark (H : Scale θ r) : (coin θ).E (fun j => flag (j = true)) = θ := by
  rw [coin_e H.pos.le (by linarith [H.small])]
  simp [flag]

theorem sepWide (wide : 10^16 ≤ (n:ℝ)*s^2) : 1 ≤ log (2+n*s^2) := by
  rw [le_log_iff_exp_le (by positivity)]
  linarith [exp_one_lt_d9]

theorem sepAverage (H : Scale θ r) (u : Row n) (s : ℝ) :
    (marks n θ).E (fun a =>
      8 * ∑ c : Cell n, ((max (u c.1 + 8*s) 0)^2 / 4 * flag (a c.2 = true))) =
       2*n*θ*(∑ i, (max (u i+8*s) 0)^2) := by
  let cost := ∑ i, (max (u i+8*s) 0)^2
  have eq (a : Marks n) :
      8 * (∑ c : Cell n, ((max (u c.1 + 8*s) 0)^2 / 4 * flag (a c.2 = true))) =
        (2*cost) * ∑ j, flag (a j = true) := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    unfold cost
    rw [← Finset.sum_mul, ← Finset.sum_div]
    ring
  simp only [eq,Law.smul]
  rw [marks,sepMean n (coin θ) (fun a => flag (a = true)),sepMark H]
  unfold cost
  ring

theorem sepTiltRow (H : Scale θ r) (u : Row n) (s : ℝ) (f : Board n → ℝ)
    (h : ∀ a : Marks n, t * (bits θ u a).E f ≤
      8 * (∑ c : Cell n, ((max (u c.1+8*s) 0)^2 / 4 * flag (a c.2 = true))) +
      exp t * (((n+l-1).choose l:ℝ) * ∏ i, tilt (1/4) (a i))) :
    t * pay θ u f ≤ 2*n*θ*(∑ i, (max (u i+8*s) 0)^2) +
      exp t * (((n+l-1).choose l:ℝ) * exp (-(n*θ*(1/4)^2/16))) := by
  have e := (marks n θ).mono h
  rw [Law.smul,Law.add,sepAverage H,Law.smul,Law.smul] at e
  refine e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (exp_pos _).le))
  exact random_support (coin θ) (fun b => b = true) (by norm_num) (by norm_num) (sepMark H).ge

theorem sepTiltMix (H : Scale θ r) (b : ι → ℝ) (ν : Law ι) (f : Board n → ℝ)
    (tail : ν.E (fun i => (max (b i+8*s) 0)^2) ≤ 4*s^2/(n*s^2)^4)
    (h : ∀ z : Fin n → ι, t * pay θ (b ∘ z) f ≤
       2*n*θ*(∑ i, (max ((b ∘ z) i+8*s) 0)^2) + 1/100) :
    t * (sepBoard n b ν θ).E f ≤ 2*n*θ*(n*(4*s^2/(n*s^2)^4))+1/100 := by
  have e := (Law.joint (fun _ : Fin n => ν)).mono h
  rw [Law.smul,Law.add,Law.smul,Law.const] at e
  rw [sepBoard_eq]
  simp only [Function.comp_apply] at e ⊢
  rw [sepMean n ν (fun i => (max (b i+8*s) 0)^2)] at e
  have := H.pos
  exact e.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _))
      (by positivity)) le_rfl)

variable [NeZero n]

theorem sepStrongFixed (H : Scale θ r) (u : Row n) (a : Marks n)
    (hu : ∀ i, |u i| ≤ r)
    (hl : 0 < l) (hs : 0 < s) (hscale : 96 ≤ (l:ℝ)*s^2) :
    (bits θ u a).E (fun A => flag (value A < 1/2-s)) ≤
      ((n+l-1).choose l:ℝ) * ∏ i, tilt (1/4) (u i = 0) := by
  refine net (Equiv.refl _) (Equiv.refl _) _ (fun i j => probBit θ u a (i,j))
    (right H _ a hu) (fun i => u i = 0) ?_ ?_ hl hs hscale _ strong
  · intro i j
    exact H.prob a (c:=(i,j)) (hu i)
  · intro i h j
    simp only [probBit,h,mul_zero,ite_self]
    norm_num [Edge2.Regular]

theorem sepStrong (b : ι → ℝ) (ν : Law ι) (H : Scale θ r) (hb : ∀ i, |b i| ≤ r/2)
    (hs : 0<s) (hs1 : s ≤ 1) (wide : 10^16 ≤ (n:ℝ)*s^2)
    (mark : 1000000*log (2+n*s^2) ≤ (n:ℝ)*θ*s^2)
    (heavy : θ ≤ ν.E (fun i => flag (b i=0))) :
    (sepBoard n b ν θ).E (fun A => flag (value A < 1/2-s)) ≤ 1/100 := by
  obtain ⟨l,hl,hscale,err⟩ := multiset hs hs1 rfl (sepWide wide) mark
  rw [sepBoard_eq]
  let p := Law.joint (fun _ : Fin n => ν)
  have hp (z : Fin n → ι) :
      pay θ (b ∘ z) (fun A => flag (value A < 1/2-s)) ≤
      ((n+l-1).choose l:ℝ) * ∏ i, tilt (1/4) (b (z i) = 0) :=
    ((marks n θ).mono (fun a => sepStrongFixed H (b ∘ z) a
      (fun i => (hb (z i)).trans (by linarith [H.radius])) hl hs hscale)).trans
        ((marks n θ).const _).le
  refine (p.mono hp).trans (le_trans ?_ err)
  rw [Law.smul]
  exact mul_le_mul_of_nonneg_left (random_support ν (fun i => b i = 0) (by norm_num)
    (by norm_num) heavy) (Nat.cast_nonneg _)

#print axioms sepStrong
#print axioms sepTiltMix
end
end Matched.Center
