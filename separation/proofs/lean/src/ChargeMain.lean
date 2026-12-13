import ChargeAvg
import ChargeScalar
import HellWeight

/-! Removing the cutoff under each actual prior. For row i, stopping
with its bias zeroed ensures a shared observation tree for all candidate
values of that bias. The midpoint pays at most a single row of overshoot. -/

namespace Matched.Center
open Finset Real
noncomputable section

theorem charge_main {ι : Type} [Fintype ι] {n N L : ℕ} {s r θ H x : ℝ} {t : DT n}
    (P : Prior ι L s r θ x) (p : Law ι) (hp : p=P.weak ∨ p=P.strong) (ok : Ok ∅ N t)
    (scale : Scale θ r) (hs : 0<s) (hx : x=(n:ℝ)*s^2) (hw : 10^16 ≤ x)
    (hH : 0<H) (hnr : (n:ℝ)*r^2≤H) (hN : (N:ℝ) ≤ H/(10^20*s^2)) :
    |(priorLaw n P.b p θ).E (eval t) -
      priorPay P.b p θ (fun v => eval (weighted v H ∅ t))| ≤ 1/50 := by
  let T := H/4
  have ht : 0 ≤ T := by unfold T; positivity
  let B := 512*θ*(T+((n:ℝ)+1)*r^2)+32*r^2*n*θ^2
  have hB : 0 ≤ B := by
    have hθ := scale.pos
    unfold B
    positivity
  have hb (k : ι) : |P.b k| ≤ r := (P.bound k).trans (by linarith [scale.radius])
  apply (charge_weight P.b p ok hH).trans
  refine le_trans ?_ (charge_arith scale hs hx hw hH hnr hN)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine charge_all P p hp hw hB scale (fun v => star_sum v T ok)
    (fun v => star_limit v T ok ht) ?_
  intro i v hv k j
  exact hellReads scale hv (hb k) (hb j) (stop_ok (Function.update v i 0) T ok)
    (stop_cap i v T ok ht hv (hellMid (hb k) (hb j)))

#print axioms charge_main
end
end Matched.Center
