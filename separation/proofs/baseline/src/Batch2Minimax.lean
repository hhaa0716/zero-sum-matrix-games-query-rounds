import Batch2Posterior

/-! From a Bayesian protocol with a pathwise truncation certificate to one
prior-independent dyadic mixture over the same finite family of legal trees. -/
namespace Batch2
open Finset Real
noncomputable section
variable {A T : Type} [Fintype A] [Fintype T] [Nonempty A] [Nonempty T]

/-- Exact minimax for losses. -/
theorem remove_prior (bad : A → T → ℝ) {v : ℝ}
    (bayes : ∀ p : A → ℝ, Prob p → ∃ q : T → ℝ, Prob q ∧
      E p (fun a => E q (bad a)) ≤ v) :
    ∃ q : T → ℝ, Prob q ∧ ∀ a, E q (bad a) ≤ v := by
  by_contra h
  have notExists : ¬ ∃ q ∈ stdSimplex ℝ T, ∀ a, ∑ t, bad a t * q t ≤ v := by
    rintro ⟨q,hq,c⟩
    apply h
    exact ⟨q,hq,fun a => by simpa only [E,mul_comm] using c a⟩
  obtain ⟨p,hp,worse⟩ := Paper01.GameAlternative.row_of_infeasible bad v notExists
  obtain ⟨q,hq,g⟩ := bayes p hp
  have some : ∃ t, 0 < q t := by
    by_contra! e
    have hn := sum_nonpos (s:=univ) (f:=q) (fun t _ => e t)
    linarith [hq.2]
  obtain ⟨t,ht⟩ := some
  have ex : E p (fun a => E q (bad a)) = ∑ u, q u * ∑ a, p a * bad a u := by
    simp only [E,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [ex] at g
  have strict : (∑ u, q u * v) < ∑ u, q u * ∑ a, p a * bad a u :=
    sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (worse u).le (hq.1 u))
      ⟨t,mem_univ _,mul_lt_mul_of_pos_left (worse t) ht⟩
  rw [← sum_mul,hq.2,one_mul] at strict
  exact (not_lt_of_ge g) strict

/-- Rounding down and putting the remaining atoms on a fixed fallback tree.
For each loss vector taking values in [0,1], loss increases by at most |T|/N. -/
theorem integer_weights {q : T → ℝ} (hq : Prob q) (N : ℕ) (hN : 0 < N) :
    ∃ m : T → ℕ, (∑ t, m t) = N ∧ ∀ b : T → ℝ, (∀ t, 0 ≤ b t) → (∀ t, b t ≤ 1) →
      E (fun t => (m t:ℝ)/N) b ≤ E q b + (Fintype.card T:ℝ) / N := by
  classical
  let u : T := Classical.arbitrary T
  let k (t : T) := ⌊(N:ℝ)*q t⌋₊
  have nn (t : T) : 0 ≤ (N:ℝ)*q t := mul_nonneg (by positivity) (hq.1 t)
  have low (t : T) : (k t:ℝ) ≤ (N:ℝ)*q t := Nat.floor_le (nn t)
  have high (t : T) : (N:ℝ)*q t ≤ (k t:ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have le : ∑ t, k t ≤ N := by
    have e := sum_le_sum (s:=univ) (fun t _ => low t)
    rw [← mul_sum,hq.2,mul_one] at e
    exact_mod_cast e
  let d := N - ∑ t, k t
  have ld : d ≤ Fintype.card T := by
    have e := sum_le_sum (s:=univ) (fun t _ => high t)
    rw [← mul_sum,hq.2,mul_one,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
    have e' : N ≤ ∑ t, k t + Fintype.card T := by exact_mod_cast e
    unfold d;omega
  let m (t : T) := k t + if t=u then d else 0
  refine ⟨m,?_,?_⟩
  · simp only [m,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    unfold d;omega
  intro b lo hi
  have g : 0 < (N:ℝ) := by positivity
  calc
    _ = (∑ t, (k t:ℝ)/N*b t) + (d:ℝ)/N*b u := by
      unfold E m
      simp [Nat.cast_add,add_div,add_mul,sum_add_distrib,ite_div,ite_mul]
    _ ≤ _ := by
      apply add_le_add
      · apply sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_right _ (lo t)
        rw [div_le_iff₀ g,mul_comm]
        exact low t
      · exact (mul_le_of_le_one_right (by positivity) (hi u)).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast ld) g.le)

/-- Input a per-prior mixture of legal truncated trees, jointly coupled with
an untruncated gap and a number of blocks. The losses are covered by the
two bad events on the same path. This is not a per-input Bayes claim. -/
def Coupled (bad : A → T → ℝ) (p : A → ℝ) : Prop :=
  ∃ (q : T → ℝ) (g c : A → T → ℝ) (u b : ℝ), Prob q ∧ 0 < u ∧ 0 < b ∧
    (∀ a t, 0 ≤ g a t) ∧ (∀ a t, 0 ≤ c a t) ∧
    (∀ a t, g a t ≤ 32768*u → c a t ≤ 32*b → bad a t = 0) ∧
    E p (fun a => E q (g a)) ≤ 1962*u ∧ E p (fun a => E q (c a)) ≤ 2*b

omit [Nonempty A] [Nonempty T] in
theorem truncate {bad : A → T → ℝ} (hi : ∀ a t, bad a t ≤ 1)
    {p : A → ℝ} (hp : Prob p) (h : Coupled bad p) :
    ∃ q : T → ℝ, Prob q ∧ E p (fun a => E q (bad a)) ≤ 1/8 := by
  obtain ⟨q,g,c,u,b,hq,hu,hb,hg,hc,good,hg',hc'⟩ := h
  let r := (32768*u)⁻¹
  let s := (32*b)⁻¹
  have hr : 0 ≤ r := by unfold r;positivity
  have hs : 0 ≤ s := by unfold s;positivity
  have rg : r*(32768*u) = 1 := inv_mul_cancel₀ (by positivity)
  have sb : s*(32*b) = 1 := inv_mul_cancel₀ (by positivity)
  have point (a : A) (t : T) : bad a t ≤ r*g a t + s*c a t := by
    have g0 := mul_nonneg hr (hg a t)
    have c0 := mul_nonneg hs (hc a t)
    by_cases large : 32768*u < g a t
    · linarith [mul_le_mul_of_nonneg_left large.le hr,hi a t]
    by_cases many : 32*b < c a t
    · linarith [mul_le_mul_of_nonneg_left many.le hs,hi a t]
    rw [good a t (le_of_not_gt large) (le_of_not_gt many)]
    exact add_nonneg g0 c0
  refine ⟨q,hq,?_⟩
  have avg (a : A) : E q (bad a) ≤ r * E q (g a) + s * E q (c a) := by
    rw [← E_mul,← E_mul,← E_add]
    exact E_mono hq (point a)
  apply (E_mono hp avg).trans
  rw [E_add,E_mul,E_mul]
  linarith [mul_le_mul_of_nonneg_left hg' hr,mul_le_mul_of_nonneg_left hc' hs]

theorem finite_tape (bad : A → T → ℝ)
    (lo : ∀ a t, 0 ≤ bad a t) (hi : ∀ a t, bad a t ≤ 1)
    (bayes : ∀ p, Prob p → Coupled bad p) :
    ∃ (k : ℕ) (m : T → ℕ), (∑ t, m t) = 2^k ∧
      ∀ a, E (fun t => (m t:ℝ)/(2:ℝ)^k) (bad a) < 1/4 := by
  obtain ⟨q,hq,good⟩ := remove_prior bad (v:=1/8) (fun p hp => truncate hi hp (bayes p hp))
  let k := 16 * Fintype.card T
  have hk : 16 * Fintype.card T < 2^k := Nat.lt_two_pow_self
  obtain ⟨m,eq,e⟩ := integer_weights hq (2^k) (by positivity)
  refine ⟨k,m,eq,?_⟩
  intro a
  have bound := e (bad a) (lo a) (hi a)
  push_cast at bound
  have rem : (Fintype.card T:ℝ) / 2^k < 1/16 := by
    rw [div_lt_iff₀ (by positivity)]
    have h : 16 * (Fintype.card T:ℝ) < (2:ℝ)^k := by exact_mod_cast hk
    linarith
  linarith [good a]

#print axioms remove_prior
#print axioms integer_weights
#print axioms truncate
#print axioms finite_tape
end
end Batch2

