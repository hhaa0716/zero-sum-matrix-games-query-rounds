import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The matrix strategy and harmonic error estimate from §§4–5.
The input consists of the candidates produced on a successful trial, the
one-step potential charges, and the marking bounds. The conclusion constructs
one strategy on the original columns that is simultaneously good for all rows. -/

namespace Paper01.Upper.InverseMix

open Finset

def simplex {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1

def rowPay {m n : ℕ} (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j, A i j * y j

def mixture {n T : ℕ} (weights : Fin T → ℝ) (ys : Fin T → Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ t, weights t * ys t j

theorem simplex_mixture {n T : ℕ} {weights : Fin T → ℝ} {ys : Fin T → Fin n → ℝ}
    (hw : simplex weights) (hy : ∀ t, simplex (ys t)) : simplex (mixture weights ys) := by
  constructor
  · exact fun j => sum_nonneg fun t _ => mul_nonneg (hw.1 t) ((hy t).1 j)
  · unfold mixture
    rw [sum_comm]
    simpa only [← mul_sum, fun t => (hy t).2, mul_one] using hw.2

theorem rowPay_mixture {m n T : ℕ} (A : Fin m → Fin n → ℝ)
    (ys : Fin T → Fin n → ℝ) (weights : Fin T → ℝ) (i : Fin m) :
    rowPay A (mixture weights ys) i = ∑ t, weights t * rowPay A (ys t) i := by
  simp only [rowPay, mixture, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by ring

theorem harmonic {T : ℕ} (e : Fin T → ℝ) (he : ∀ t, 0 < e t) :
    (T : ℝ)^2 ≤ (∑ t, e t) * ∑ t, 1/e t := by
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) (ι := Fin T) univ
    (r := fun _ => 1) (f := e) (g := fun t => 1/e t)
    (fun t _ => (he t).le) (fun t _ => (one_div_pos.mpr (he t)).le)
    (fun t _ => by simp [one_div, (he t).ne'])
  simpa using hc

theorem inverse_total_pos {T : ℕ} (hT : 0 < T) {e : Fin T → ℝ}
    (he : ∀ t, 0 < e t) : 0 < ∑ t, 1/e t :=
  sum_pos' (fun t _ => (one_div_pos.mpr (he t)).le)
    ⟨⟨0, hT⟩, mem_univ _, one_div_pos.mpr (he _)⟩

theorem inverseWeight_simplex {T : ℕ} (hT : 0 < T) (e : Fin T → ℝ)
    (he : ∀ t, 0 < e t) :
    simplex (fun t => (1/e t) / (∑ u, 1/e u)) := by
  have hZ := inverse_total_pos hT he
  constructor
  · exact fun t => div_nonneg (one_div_pos.mpr (he t)).le hZ.le
  · have distrib (z : ℝ) (f : Fin T → ℝ) :
        (∑ t, f t/z) = (∑ t, f t)/z := by simp only [div_eq_mul_inv, ← sum_mul]
    rw [distrib, div_self hZ.ne']

/-- Each row has its own marked set. A marked trial costs at most one
unit in the unnormalized inverse-weighted sum, regardless of its error. -/
theorem inverse_average {T : ℕ} (hT : 0 < T) (e a : Fin T → ℝ)
    (p : ℝ) (marks : Finset (Fin T)) (he : ∀ t, 0 < e t)
    (clean : ∀ t, t ∉ marks → a t ≤ p) (marked : ∀ t ∈ marks, a t ≤ p + e t) :
    (∑ t, ((1/e t) / (∑ u, 1/e u)) * a t) ≤
      p + (marks.card : ℝ)/(∑ u, 1/e u) := by
  classical
  let Z := ∑ u, 1/e u
  have hZ : 0 < Z := inverse_total_pos hT he
  have bound (t : Fin T) :
      (1/e t) * a t ≤ (1/e t)*p + (if t ∈ marks then 1 else 0) := by
    by_cases ht : t ∈ marks
    · simp only [if_pos ht]
      calc
        _ ≤ (1/e t) * (p + e t) := mul_le_mul_of_nonneg_left (marked t ht) (one_div_pos.mpr (he t)).le
        _ = _ := by rw [mul_add, one_div_mul_cancel (he t).ne']
    · simpa [ht] using mul_le_mul_of_nonneg_left (clean t ht) (one_div_pos.mpr (he t)).le
  have hsum : (∑ t, (1/e t)*a t) ≤ Z*p + marks.card := by
    calc
      _ ≤ ∑ t, ((1/e t)*p + (if t ∈ marks then (1:ℝ) else 0)) :=
        sum_le_sum (fun t _ => bound t)
      _ = _ := by rw [sum_add_distrib, ← sum_mul]; simp [Z]
  change (∑ t, ((1/e t) / Z)*a t) ≤ p + marks.card/Z
  have rearrange (t : Fin T) : ((1/e t) / Z)*a t = ((1/e t)*a t)/Z := by ring
  have distrib (f : Fin T → ℝ) : (∑ t, f t/Z) = (∑ t, f t)/Z := by
    simp only [div_eq_mul_inv, ← sum_mul]
  simp only [rearrange, distrib]
  apply (div_le_iff₀ hZ).mpr
  rw [add_mul, div_mul_cancel₀ _ hZ.ne', mul_comm p Z]
  exact hsum

/-- The returned strategy depends only on the observed LP values and candidate
strategies. Neither the potential charges nor the marking bounds occur in it. -/
noncomputable def denseMix {n T : ℕ} (ys : Fin T → Fin n → ℝ)
    (workValue : Fin T → ℝ) (v δ : ℝ) : Fin n → ℝ :=
  let e := fun t => max (workValue t - v) 0 + δ
  mixture (fun t => (1/e t)/(∑ u, 1/e u)) ys

/-- Dense single-trial certificate for the actual query-local strategy.
H=1 handles §4; §5 permits more markings. -/
theorem dense_trial_mixture {m n T H : ℕ} (hT : 0 < T)
    (A : Fin m → Fin n → ℝ) (ys : Fin T → Fin n → ℝ)
    (workValue charge : Fin T → ℝ) (marks : Fin m → Finset (Fin T))
    (v δ C : ℝ) (hδ : 0 < δ) (hy : ∀ t, simplex (ys t))
    (hcharge : ∀ t, 0 ≤ charge t) (total : ∑ t, charge t ≤ C)
    (cost : ∀ t, workValue t ≤ v + 2*δ + charge t)
    (upper : ∀ t i, rowPay A (ys t) i ≤ workValue t)
    (clean : ∀ i t, t ∉ marks i → rowPay A (ys t) i ≤ v + 5*δ)
    (limited : ∀ i, (marks i).card ≤ H) :
    let y := denseMix ys workValue v δ
    simplex y ∧ ∀ i, rowPay A y i ≤ v + 5*δ + H*(C + 3*T*δ)/(T:ℝ)^2 := by
  let e := fun t => max (workValue t - v) 0 + δ
  have he (t : Fin T) : 0 < e t := add_pos_of_nonneg_of_pos (le_max_right _ _) hδ
  let Z := ∑ t, 1/e t
  have hZ : 0 < Z := inverse_total_pos hT he
  let weights := fun t => (1/e t)/Z
  change simplex (mixture weights ys) ∧ ∀ i, rowPay A (mixture weights ys) i ≤ _
  refine ⟨simplex_mixture (inverseWeight_simplex hT e he) hy, ?_⟩
  intro i
  have err (t : Fin T) : e t ≤ 3*δ + charge t := by
    dsimp [e]
    rcases le_total (workValue t - v) 0 with hl | hl
    · rw [max_eq_right hl]; linarith [hcharge t]
    · rw [max_eq_left hl]; linarith [cost t]
  have esum : (∑ t, e t) ≤ C + 3*T*δ := by
    calc
      _ ≤ ∑ t, (3*δ + charge t) := sum_le_sum (fun t _ => err t)
      _ = T*(3*δ) + ∑ t, charge t := by simp [sum_add_distrib]
      _ ≤ _ := by linarith
  have cs : (T:ℝ)^2 ≤ (C+3*T*δ)*Z :=
    (harmonic e he).trans (mul_le_mul_of_nonneg_right esum hZ.le)
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have frac : 1/Z ≤ (C+3*T*δ)/(T:ℝ)^2 := by
    apply (div_le_div_iff₀ hZ (by positivity)).mpr
    simpa using cs
  have weighted := inverse_average hT e (fun t => rowPay A (ys t) i) (v+5*δ) (marks i) he
    (clean i) (fun t _ => by
      dsimp [e]
      linarith [upper t i, le_max_left (workValue t - v) 0])
  rw [rowPay_mixture]
  change (∑ t, ((1/e t)/Z)*rowPay A (ys t) i) ≤ _
  calc
    _ ≤ v+5*δ+(marks i).card/Z := weighted
    _ ≤ v+5*δ+(H:ℝ)/Z := by gcongr; exact_mod_cast limited i
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left frac (show (0:ℝ) ≤ H by positivity)
      linarith only [show (H:ℝ)/Z ≤ H*(C+3*T*δ)/(T:ℝ)^2 by simpa [div_eq_mul_inv, mul_assoc] using h]

theorem dense_trial {m n T H : ℕ} (hT : 0 < T)
    (A : Fin m → Fin n → ℝ) (ys : Fin T → Fin n → ℝ)
    (workValue charge : Fin T → ℝ) (marks : Fin m → Finset (Fin T))
    (v δ C : ℝ) (hδ : 0 < δ) (hy : ∀ t, simplex (ys t))
    (hcharge : ∀ t, 0 ≤ charge t) (total : ∑ t, charge t ≤ C)
    (cost : ∀ t, workValue t ≤ v + 2*δ + charge t)
    (upper : ∀ t i, rowPay A (ys t) i ≤ workValue t)
    (clean : ∀ i t, t ∉ marks i → rowPay A (ys t) i ≤ v + 5*δ)
    (limited : ∀ i, (marks i).card ≤ H) :
    ∃ y, simplex y ∧ ∀ i, rowPay A y i ≤ v + 5*δ + H*(C + 3*T*δ)/(T:ℝ)^2 :=
  ⟨denseMix ys workValue v δ, dense_trial_mixture hT A ys workValue charge marks v δ C
    hδ hy hcharge total cost upper clean limited⟩

/-- Rounding up the trial count chosen in the manuscript provides the
square in the denominator, including the case in which the ceiling is one. -/
theorem ceil_trials {H C target : ℝ}
    (hH : 0 < H) (hC : 0 < C) (hg : 0 < target) :
    let T := ⌈Real.sqrt (2*H*C/target)⌉₊
    0 < T ∧ 2*H*C ≤ target*(T:ℝ)^2 := by
  let x := 2*H*C/target
  have hx : 0 < x := div_pos (mul_pos (mul_pos (by norm_num) hH) hC) hg
  have hbound := Nat.le_ceil (Real.sqrt x)
  have hroot := Real.sqrt_pos.2 hx
  have hround : (0:ℝ) < ⌈Real.sqrt x⌉₊ := lt_of_lt_of_le hroot hbound
  constructor
  · exact_mod_cast hround
  · change 2*H*C ≤ target * (⌈Real.sqrt x⌉₊ : ℝ)^2
    have hsq : x ≤ (⌈Real.sqrt x⌉₊ : ℝ)^2 :=
      calc
        x = (Real.sqrt x)^2 := (Real.sq_sqrt hx.le).symm
        _ ≤ _ := sq_le_sq' (by linarith) hbound
    have scaled := (div_le_iff₀ hg).mp hsq
    linarith

theorem trial_parameters {H C δ target : ℝ} {T : ℕ} (hT : 0 < T)
    (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hbudget : (5 + 3*H)*δ ≤ target/2)
    (hscale : 2*H*C ≤ target*(T:ℝ)^2) :
    5*δ + H*(C + 3*T*δ)/(T:ℝ)^2 ≤ target := by
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have ht : (0:ℝ) < T := by linarith
  have costBound : H*C/(T:ℝ)^2 ≤ target/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have noiseBound : (3*H*δ)/(T:ℝ) ≤ 3*H*δ := by
    apply (div_le_iff₀ ht).mpr
    simpa using mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 3*H*δ by positivity)
  have split : H*(C + 3*T*δ)/(T:ℝ)^2 = H*C/(T:ℝ)^2 + (3*H*δ)/T := by
    field_simp
  rw [split]
  linarith

/-- In §4 one marking is allowed, and tolerance target/16 suffices. -/
theorem single_mark_parameters {C target : ℝ} (hC : 0 < C) (hg : 0 < target) :
    let T := ⌈Real.sqrt (2*C/target)⌉₊
    0 < T ∧ 5*(target/16) + (C+3*T*(target/16))/(T:ℝ)^2 ≤ target := by
  obtain ⟨ht, hscale⟩ := ceil_trials (H := 1) (by norm_num) hC hg
  simp only [mul_one] at ht hscale
  refine ⟨ht, ?_⟩
  simpa only [one_mul] using trial_parameters ht (H := 1) (by norm_num) (by positivity)
    (show (5+3*1)*(target/16) ≤ target/2 by linarith) (by simpa only [mul_one] using hscale)

/-- The §5 parameters for arbitrary positive marking multiplicity. -/
theorem multi_mark_parameters {H C target : ℝ} (hH : 0 < H)
    (hC : 0 < C) (hg : 0 < target) :
    let δ := target/(16*(H+1))
    let T := ⌈Real.sqrt (2*H*C/target)⌉₊
    0 < T ∧ 5*δ + H*(C+3*T*δ)/(T:ℝ)^2 ≤ target := by
  obtain ⟨ht, hscale⟩ := ceil_trials hH hC hg
  refine ⟨ht, trial_parameters ht hH.le (by positivity) ?_ hscale⟩
  have hd : 0 < 16*(H+1) := by linarith
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_pos hH hg]

#print axioms dense_trial
#print axioms dense_trial_mixture
#print axioms single_mark_parameters
#print axioms multi_mark_parameters

end Paper01.Upper.InverseMix
