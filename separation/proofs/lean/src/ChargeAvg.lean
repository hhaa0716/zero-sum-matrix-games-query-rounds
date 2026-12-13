import ChargeMoment
import ChargeStop
import HellReads

/-! Resampling the current row preserves its stopping rule. Apply the
tail-moment estimate conditionally and sum over the distinct-row clocks. -/

namespace Matched.Center
open Finset Real
noncomputable section
variable {ι : Type} [Fintype ι] {n N L : ℕ} {s r θ x T B : ℝ} {t : DT n}

private theorem charge_nonnegE {α : Type} [Fintype α] (p : Law α)
    {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) : 0 ≤ p.E g :=
  (p.const 0).ge.trans (p.mono hg)

private theorem charge_sumE {α : Type} [Fintype α] (p : Law α)
    (f : Fin n → α → ℝ) : p.E (fun a => ∑ i, f i a) = ∑ i, p.E (f i) := by
  simp only [Law.E,Finset.mul_sum]
  rw [sum_comm]

theorem charge_sumPrior (b : ι → ℝ) (p : Law ι) (θ : ℝ)
    (f : Fin n → Row n → Board n → ℝ) :
    priorPay b p θ (fun v A => ∑ i, f i v A) = ∑ i, priorPay b p θ (f i) := by
  simp only [priorPay,pay,charge_sumE]

theorem charge_priorMono (b : ι → ℝ) (p : Law ι) (θ : ℝ)
    {f g : Row n → Board n → ℝ} (h : ∀ v A, f v A ≤ g v A) :
    priorPay b p θ f ≤ priorPay b p θ g :=
  Law.mono _ (fun _ => Law.mono _ (fun _ => Law.mono _ (h _)))

theorem charge_row (P : Prior ι L s r θ x) (p : Law ι)
    (hp : p = P.weak ∨ p = P.strong) (hw : 10^16 ≤ x) (hB : 0 ≤ B)
    (i : Fin n) (scale : Scale θ r)
    (cmp : ∀ v : Row n, (∀ j, |v j| ≤ r) → ∀ k j,
      pay θ (Function.update v i (P.b k)) (star v T i t) ≤
        2 * pay θ (Function.update v i (P.b j)) (star v T i t) +
          4 * n * (P.b k-P.b j)^2 * B) :
    priorPay P.b p θ (fun v A => (v i)^2 * star v T i t A) ≤
      258*s^2 * priorPay P.b p θ (fun v => star v T i t) +
      8*n*B*(s^4/x^4+(s^2/x^4)*(10^4*s^2)) := by
  let a := fun _ : Fin n => p
  let C := 8*n*B*(s^4/x^4+(s^2/x^4)*(10^4*s^2))
  let f (z : Fin n → ι) := pay θ (P.b ∘ z) (fun A => ((P.b ∘ z) i)^2 * star (P.b ∘ z) T i t A)
  let g (z : Fin n → ι) := pay θ (P.b ∘ z) (star (P.b ∘ z) T i t)
  change (Law.joint a).E f ≤ 258*s^2 * (Law.joint a).E g + C
  rw [Law.fresh a i f,Law.fresh a i g,← Law.smul]
  conv_rhs => rhs; rw [← (Law.joint a).const C]
  rw [← Law.add]
  apply Law.mono
  intro z
  let v := P.b ∘ z
  let W (k : ι) := pay θ (Function.update v i (P.b k)) (star v T i t)
  have W0 (k : ι) : 0 ≤ W k :=
    charge_nonnegE _ (fun _ => charge_nonnegE _ (fun _ => (hellReadsBound _ _).1))
  have upd (k : ι) : P.b ∘ Function.update z i k = Function.update v i (P.b k) := by
    funext j
    by_cases e : j=i <;> simp [e,v]
  have st (k : ι) : star (Function.update v i (P.b k)) T i t = star v T i t := by
    funext A
    simp [star]
  have ef (k : ι) : f (Function.update z i k) = (P.b k)^2 * W k := by
    unfold f
    rw [upd,Function.update_self,st]
    simp only [W,pay,Law.smul]
  have eg (k : ι) : g (Function.update z i k) = W k := by
    unfold g
    rw [upd,st]
  simp only [ef,eg]
  exact charge_moment P p hp hw hB W W0
    (cmp v (fun j => (P.bound (z j)).trans (by linarith [scale.radius])))

theorem charge_all (P : Prior ι L s r θ x) (p : Law ι)
    (hp : p = P.weak ∨ p = P.strong) (hw : 10^16 ≤ x) (hB : 0 ≤ B)
    (scale : Scale θ r)
    (clocks : ∀ v A, ∑ i, star v T i t A ≤ (N:ℝ))
    (dom : ∀ v A, min T (charge v (observed ∅ t A)) ≤ ∑ i, (v i)^2 * star v T i t A)
    (cmp : ∀ (i : Fin n) (v : Row n), (∀ j, |v j| ≤ r) → ∀ k j,
      pay θ (Function.update v i (P.b k)) (star v T i t) ≤
        2 * pay θ (Function.update v i (P.b j)) (star v T i t) +
          4 * n * (P.b k-P.b j)^2 * B) :
    priorPay P.b p θ (fun v A => min T (charge v (observed ∅ t A))) ≤
      258*s^2*N + n*(8*n*B*(s^4/x^4+(s^2/x^4)*(10^4*s^2))) := by
  have h := charge_priorMono P.b p θ dom
  rw [charge_sumPrior P.b p θ (fun i v A => (v i)^2 * star v T i t A)] at h
  refine h.trans ((sum_le_sum (fun i _ => charge_row P p hp hw hB i scale (cmp i))).trans ?_)
  have c := charge_priorMono P.b p θ (f := fun v A => ∑ i, star v T i t A)
    (g := fun _ _ => (N:ℝ)) clocks
  rw [charge_sumPrior P.b p θ (fun i v => star v T i t)] at c
  have e : priorPay P.b p θ (fun _ : Row n => fun _ => (N:ℝ)) = N := by
    simp only [priorPay,pay,Law.const]
  rw [e] at c
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left c (by positivity)) le_rfl

#print axioms charge_all
end
end Matched.Center
