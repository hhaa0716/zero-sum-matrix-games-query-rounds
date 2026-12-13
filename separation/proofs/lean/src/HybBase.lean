import CutScalar

namespace Matched.Center
open Real Finset Posterior
noncomputable section
variable {n N : ℕ} {H : ℝ} {S : Finset (Cell n)} {c : Cell n}

theorem charge_ge (v : Row n) (S : Finset (Cell n)) : 0 ≤ charge v S :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem charge_ins (v : Row n) (hc : c ∉ S) :
    charge v (insert c S) = charge v S + (v c.1)^2 := by
  rw [charge,charge,sum_insert hc,add_comm]

theorem reads_bounds (i : Fin n) (S : Finset (Cell n)) : 0 ≤ reads i S ∧ reads i S ≤ n := by
  unfold reads
  constructor
  · positivity
  · have z : #(S.filter (fun c => c.1=i)) ≤ #(univ : Finset (Fin n)) := by
      apply card_le_card_of_injOn Prod.snd (fun c _ => mem_univ _)
      intro a ha b hb eq
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
    rw [card_univ,Fintype.card_fin] at z
    exact_mod_cast z

theorem charge_update (v : Row n) (i : Fin n) (x : ℝ) (S : Finset (Cell n)) :
    charge (Function.update v i x) S = charge (Function.update v i 0) S + reads i S*x^2 := by
  have z : reads i S*x^2 = ∑ c ∈ S, if c.1=i then x^2 else 0 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul, reads]
  rw [z,charge,charge,←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases h : c.1=i <;> simp [h]

theorem cut_bounds (hH : 0 < H) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ cut H h ∧ cut H h ≤ 1 :=
  ⟨cut_nonneg _ _, cut_le_one hH hh⟩

theorem weighted_ok {t : DT n} (ok : Ok S N t) (v : Row n) (hH : 0 < H) :
    Ok S N (weighted v H S t) := by
  induction ok with
  | @done S N z hz =>
    rw [weighted]
    apply Ok.done
    obtain ⟨nn,le⟩ := cut_bounds hH (charge_ge v S)
    rw [abs_mul,abs_of_nonneg nn]
    exact (mul_le_of_le_one_right (abs_nonneg _) le).trans hz
  | read hc _ _ il it => rw [weighted]; exact Ok.read hc il it

end
end Matched.Center


namespace Matched.Center
open Real Finset Posterior
noncomputable section
open scoped Classical

/-- Product-prior telescoping for a test allowed to depend on the entire latent row sample. -/
theorem prior_chain {ι : Type} [Fintype ι] {n : ℕ} {θ r c : ℝ}
    (b : ι → ℝ) (p q : Law ι) (g : Row n → Board n → ℝ) (hb : ∀ k, |b k| ≤ r)
    (one : ∀ (i : Fin n) (v : Row n), (∀ j, |v j| ≤ r) →
      |p.E (fun k => pay θ (Function.update v i (b k)) (g (Function.update v i (b k)))) -
       q.E (fun k => pay θ (Function.update v i (b k)) (g (Function.update v i (b k))))| ≤ c) :
    |priorPay b p θ g - priorPay b q θ g| ≤ n*c := by
  let H (k : ℕ) (i : Fin n) := if i.val < k then q else p
  let f (a : Fin n → ι) := pay θ (b ∘ a) (g (b ∘ a))
  let E (k : ℕ) := (Law.joint (H k)).E f
  have adj (k : ℕ) (hk : k < n) : |E k-E (k+1)| ≤ c := by
    let i : Fin n := ⟨k,hk⟩
    have upd (p : Law ι) (a : Fin n → ι) :
        p.E (fun u => f (Function.update a i u)) =
        p.E (fun u => pay θ (Function.update (b ∘ a) i (b u)) (g (Function.update (b ∘ a) i (b u)))) := by
      congr 1
      funext u
      have e : b ∘ (Function.update a i u) = Function.update (b ∘ a) i (b u) := by
        funext j
        by_cases h : j=i <;> simp [h]
      unfold f;rw [e]
    have step : H (k+1) = Function.update (H k) i q := by
      funext j
      by_cases h : j=i
      · subst j; simp [H,i]
      rw [Function.update_of_ne h]
      have he : j.val ≠ k := fun e => h (Fin.ext e)
      unfold H
      split <;> split <;> first | rfl | omega
    have cur : H k i = p := by simp [H,i]
    unfold E
    rw [step,Law.resample,Law.fresh (H k) i f,cur]
    apply Law.absolute
    intro a
    rw [upd,upd]
    exact one i _ (fun j => hb (a j))
  have chain (k : ℕ) (hk : k ≤ n) : |E 0 - E k| ≤ k*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (abs_sub_le _ (E k) _).trans ((add_le_add (ih (by omega)) (adj k hk)).trans_eq ?_)
      push_cast;ring
  have a : E 0 = priorPay b p θ g := by simp [E,H,f,priorPay]
  have b1 : E n = priorPay b q θ g := by
    have eq : H n = fun _ => q := by funext i; simp [H,i.isLt]
    unfold E; rw [eq]; rfl
  rw [← a,← b1]
  exact chain n le_rfl


#print axioms prior_chain
end
end Matched.Center


namespace Matched.Center.Node
open Real Finset Posterior
noncomputable section
variable {n : ℕ} {θ r x : ℝ}
variable {S : Finset (Cell n)} {D : Node n} {i : Fin n} {v : Row n} {c : Cell n}

/-- Discount the endpoint likelihood potential by the actual accumulated squared biases. -/
def bank (D : Node n) (θ r x h : ℝ) :=
  D.mass θ x * exp (64*r^4*n*θ^2 + 64*r^2*total θ (D.w θ x) - 1024*r^2*θ*h)

theorem bank_factor (D : Node n) (θ r x h : ℝ) :
    D.bank θ r x h = D.cap θ r x 0 * exp (-(1024*r^2*θ*h)) := by
  unfold bank cap cost
  rw [mul_assoc (D.mass _ _),←exp_add]
  push_cast
  ring_nf

theorem Ready.bank_nonneg (R : D.Ready i S) (scale : Scale θ r)
    (hx : |x| ≤ r) (h : ℝ) : 0 ≤ D.bank θ r x h :=
  mul_nonneg (R.mass scale hx) (exp_pos _).le

/-- The posterior step is invoked at the modulus of the queried bias. The discount
therefore removes exactly the one-step upper bound on exponential drift. -/
theorem Ready.bankStep (R : D.Ready i S) (scale : Scale θ r)
    (hx : |x| ≤ r) (hc : c ∉ S) (hv : ∀ j, |v j| ≤ r) (h : ℝ) :
    (D.push θ i v c 1).bank θ r x (h+(Function.update v i x c.1)^2) +
    (D.push θ i v c (-1)).bank θ r x (h+(Function.update v i x c.1)^2) ≤ D.bank θ r x h := by
  obtain ⟨hj,hj'⟩ := R.pos scale hx c.2
  have h1 : 64*r^2 ≤ 1 := by nlinarith [scale.radius,scale.short]
  have hb := updated hv hx i c.1
  have bound := step (by positivity) h1 scale.pos scale.small hj' (le_refl _) (hb.trans scale.short)
  have non : 0 ≤ D.cap θ r x 0 := mul_nonneg (R.mass scale hx) (exp_pos _).le
  simp only [bank_factor]
  rw [←add_mul, (R.jump hc θ x v 1).capEq hj, (R.jump hc θ x v (-1)).capEq hj,
    one_mul,neg_one_mul,← mul_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound non) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,←exp_add]
  simp only [sq_abs]
  ring_nf

theorem bank_origin (n : ℕ) (θ r x : ℝ) :
    (origin n).bank θ r x 0 = exp (64*r^4*n*θ^2) := by
  rw [bank_factor,start]
  simp

#print axioms Ready.bankStep
end
end Matched.Center.Node