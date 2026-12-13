import Edge2Balance
import Edge2Fine
import E3Growth
import V2Scale
namespace Edge2.Exact
open Finset Real Filter
noncomputable section
variable {m n k : ℕ} {s p K : ℝ}


theorem fluctuations (hp : Strict p) (eq : (m:ℝ)*p=K) :
    E (marks m p) (fun H => ((hits H).card-K)^2) ≤ K := by
  let g (b : Bool) := bit b - p
  have e (H : Row m) : ((hits H).card:ℝ)-K = ∑ i, g (H i) := by
    have h : ((hits H).card:ℝ) = ∑ i, bit (H i) := by simp [hits,bit]
    simp only [g,sum_sub_distrib,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eq]
  have f : E (atom p) g = 0 := by simp [E,atom,g,bit];ring
  have e2 : E (atom p) (fun b => g b^2) ≤ p := by
    simp [E,atom,g,bit];nlinarith [sq_nonneg p]
  simp only [e,marks]
  rw [variance (atomDist ⟨hp.1.le,hp.2.le⟩) f]
  exact (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg m)).trans_eq eq

theorem concentrate (hs : 0<s) (hu : s≤1/32) (hp : Strict p)
    (eq : (m:ℝ)*p=K) (hk : 0<K) (F : Board m n → Prop) {δ : ℝ} (hδ : 0≤δ)
    (bound : ∀ H : Row m, ((hits H).card:ℝ) ≤ 2*K →
      E (given n s H) (fun B => flag (F B)) ≤ δ) :
    E (priorLaw m n s p) (fun B => flag (F B)) ≤ δ+1/K := by
  have e (H : Row m) : E (given n s H) (fun B => flag (F B)) ≤
      δ+(1/K^2)*((hits H).card-K)^2 := by
    by_cases h : ((hits H).card:ℝ) ≤ 2*K
    · exact (bound H h).trans (le_add_of_nonneg_right (by positivity))
    have d := givenDist hs hu H n
    have a := (d.mono (fun B => flag_le (F B))).trans_eq (d.const _)
    refine a.trans (le_add_of_nonneg_of_le hδ ?_)
    rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
    nlinarith
  rw [marginal]
  have a := (marksDist m hp).mono e
  rw [E_add,(marksDist m hp).const,E_scale] at a
  refine a.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (fluctuations hp eq) (by positivity : 0 ≤ 1/K^2)).trans_eq
    (by field_simp)

theorem fair (hn : 0 < (n:ℝ)) (hm : (m:ℝ) ≤ n/4) (fine : 32768*s^2*k ≤ 1) :
    ((1+256*s^2)^n)^k * fairError m n ≤ (64/(n:ℝ))^2 := by
  have h1 : ((1+256*s^2)^n)^k ≤ exp ((n:ℝ)/128) := by
    have b : 1+256*s^2 ≤ exp (256*s^2) := by linarith [Real.add_one_le_exp (256*s^2)]
    have h := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) b n) k
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul] at h
    apply h.trans
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left fine (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have h2 : (2:ℝ)^m ≤ exp (3*(n:ℝ)/16) := by
    rw [← Real.exp_log (show (0:ℝ)<2 by norm_num),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.log_two_lt_d9,show 0 ≤ (m:ℝ) by positivity]
  have h3 : (3/4:ℝ)^n ≤ exp (-(n:ℝ)/4) := by
    have b : (3/4:ℝ) ≤ exp (-(1/4)) := by linarith [Real.add_one_le_exp (-(1/4))]
    have h := pow_le_pow_left₀ (by norm_num) b n
    rw [← Real.exp_nat_mul] at h
    exact h.trans_eq (by congr 1;ring)
  have h4 := (fairSimple m n).trans
    (mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le)
  have h5 := mul_le_mul h1 h4 (by unfold fairError;positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,← Real.exp_add] at h5
  apply h5.trans
  rw [show (n:ℝ)/128+(3*n/16+(-(n:ℝ)/4)) = -((n:ℝ)/64 + n/64) - 3*n/128 by ring]
  apply (exp_le_exp.mpr (sub_le_self _ (by positivity))).trans
  rw [exp_neg,exp_add,←sq,←inv_pow,←one_div]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (exp_pos _) hn]
  linarith [add_one_le_exp ((n:ℝ)/64)]

theorem fine (hn : 0 < (n:ℝ)) (hm : (m:ℝ) ≤ n/4)
    (hs : 0<s) (hu : s≤1/32) (hp : Strict p)
    (eq : (m:ℝ)*p=K) (hk : 0<K) (small : 65536*s^2*K ≤ 1) :
    E (priorLaw m n s p) (fun B => flag (failed 0 B)) ≤ 64/(n:ℝ)+1/K := by
  apply concentrate hs hu hp eq hk _ (by positivity)
  intro H e
  apply (Real.le_sqrt_of_sq_le ?_).trans (Real.sqrt_sq (by positivity)).le
  have h := transfer (fairDist m n) (changeBoard s H) (failed 0)
  rw [secondBoard] at h
  apply h.trans
  have u : 32768*s^2*(hits H).card ≤ 1 := by
    linarith only [small,mul_le_mul_of_nonneg_left e (sq_nonneg s)]
  exact (mul_le_mul_of_nonneg_left (fairBound (le_refl (0:ℝ)) m n) (by positivity)).trans
    (fair hn hm u)

theorem coarse (hn : 1 ≤ (n:ℝ)) (hm : (m:ℝ) ≤ n/4)
    (hs : 0<s) (hu : s≤1/32) (hp : Strict p)
    (eq : (m:ℝ)*p=K) (hk : 0<K) (small : 65536*s^2*K ≤ log n)
    (enough : 48*log n*exp (log n/4) ≤ (n:ℝ)*s^2) :
    E (priorLaw m n s p) (fun B => flag (failed s B)) ≤ 64/(n:ℝ)+1/K := by
  apply concentrate hs hu hp eq hk _ (by positivity)
  intro H e
  let k := (hits H).card
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn' : 0 < n := by exact_mod_cast hn0
  have h := (givenDist hs hu H n).mono (dominates hn' hs hu H k)
  rw [E_sum _ univ (fun (i : Fin m) (B : Board m n) =>
    certificate s 1 k H i B + certificate s (-1) k H i B)] at h
  apply h.trans
  have eh (i : Fin m) := add_le_add (certMean hs hu (le_refl k : (hits H).card ≤ k) (Or.inl rfl) i n)
    (certMean hs hu (le_refl k : (hits H).card ≤ k) (Or.inr rfl) i n)
  simp only [E_add]
  apply le_trans (sum_le_sum (fun i _ => eh i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have l := log_nonneg hn
  have h4 : drift s^k ≤ exp (log n/4) := by
    have g : drift s ≤ exp (342*s^2) := by
      unfold drift;linarith [Real.add_one_le_exp (342*s^2)]
    have b := pow_le_pow_left₀ (by unfold drift; positivity) g k
    rw [← Real.exp_nat_mul] at b
    refine b.trans (Real.exp_le_exp.mpr ?_)
    unfold k
    linarith only [small,mul_le_mul_of_nonneg_left e (sq_nonneg s),
      show 0 ≤ K*s^2 by positivity]
  have dp : 0 < drift s ^ k := by unfold drift;positivity
  have expo : -(n:ℝ)*s^2/(16*drift s^k) ≤ -(3*log n) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [enough,mul_le_mul_of_nonneg_left h4 l]
  have b : exp (-(n:ℝ)*s^2/(16*drift s^k)) ≤ 1/(n:ℝ)^3 := by
    refine (exp_le_exp.mpr expo).trans_eq ?_
    rw [Real.exp_neg,show (3:ℝ)*log n = (↑(3:ℕ):ℝ)*log n by norm_num,
      Real.exp_nat_mul,Real.exp_log hn0,one_div]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add b b) (Nat.cast_nonneg m))
  field_simp
  nlinarith

#print axioms fine
#print axioms coarse
end
end Edge2.Exact