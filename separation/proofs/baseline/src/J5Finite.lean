import J5Games
import V9Weak

namespace Matched.Center
open Real MeasureTheory Finset
noncomputable section
variable {n l : ℕ} {s θ D : ℝ}

theorem multiset (hs : 0 < s) (hs1 : s ≤ 1)
    (hD : D = log (2+n*s^2)) (big : 1 ≤ D)
    (mark : 1000000*D ≤ (n:ℝ)*θ*s^2) :
    ∃ l : ℕ, 0 < l ∧ 96 ≤ (l:ℝ)*s^2 ∧
      ((n+l-1).choose l:ℝ) * exp (-(n*θ*(1/4)^2/16)) ≤ 1/100 := by
  let l := ⌈96/s^2⌉₊
  have low : 96 ≤ (l:ℝ)*s^2 :=
    (div_le_iff₀ (by positivity : 0 < s^2)).mp (Nat.le_ceil _)
  have high : (l:ℝ)*s^2 ≤ 97 := by
    have e : (l:ℝ) < 96/s^2+1 := Nat.ceil_lt_add_one (by positivity)
    have e' := (lt_div_iff₀ (by positivity : 0 < s^2)).mp
      (show (l:ℝ)-1 < 96/s^2 by linarith)
    nlinarith
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  let a := 3*((n:ℝ)+l)/l
  have ha : 0 < a := by unfold a; positivity
  have ratio : a ≤ 3*((n:ℝ)*s^2+1) := by
    apply (div_le_iff₀ hl').mpr
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ (l:ℝ)*s^2 by linarith) (Nat.cast_nonneg n)]
  have le : log a ≤ 2*D := by
    have h : a ≤ (2+n*s^2)^2 := by nlinarith [show 0 ≤ (n:ℝ)*s^2 by positivity]
    have z := log_le_log ha h
    rw [log_pow,← hD] at z;norm_num at z;exact z
  have e : (l:ℝ)*log a + (-(n:ℝ)*(θ/32)/8) ≤ -100 := by
    apply le_of_mul_le_mul_right _ (show 0 < s^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ (l:ℝ)*s^2 by positivity),
      mul_le_mul_of_nonneg_right high (show 0 ≤ D by linarith), mark,big,
      show s^2 ≤ 1 by nlinarith]
  refine ⟨l,hl,low,?_⟩
  rw [show -(n*θ*(1/4)^2/16) = -(n:ℝ)*(θ/32)/8 by ring]
  refine (Edge2.spreadSimple n n hl (θ/32)).trans ?_
  change a^l * _ ≤ _
  have eq : a^l = exp (l*log a) := by rw [exp_nat_mul,exp_log ha]
  rw [eq,← exp_add]
  refine (exp_le_exp.mpr e).trans ?_
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 100])

variable {N : ℕ} {Q τ B ε R : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite [NeZero n] (le : τ ≤ s) (P : Pair ⌈40*log n⌉₊ s B ε)
    (hn : 10 ≤ (n:ℝ)) (hs : 0 < s) (hs1 : s ≤ 1)
    (H : Scale θ (2*B*s)) (he : θ ≤ ε)
    (hD : D = log (2+n*s^2)) (big : 1 ≤ D)
    (mark : 1000000*D ≤ (n:ℝ)*θ*s^2)
    (full : 0 ≤ R)
    (growth : 64*(2*B*s)^4*n*θ^2 + 1024*(2*B*s)^4*R*θ ≤ log n)
    (alg : Estimator n μ τ Q) :
    R/20 ≤ Q := by
  obtain ⟨l,hl,hscale,err⟩ := multiset hs hs1 hD big mark
  have weak := (weakProb H P rfl hl hs hscale (n:=n)).trans err
  have strong := (strongProb H P rfl he hl hs hscale (n:=n)).trans err
  let N := ⌊R⌋₊
  have hn0 : 0 < (n:ℝ) := by linarith
  have close (t : DT n) (ht : Ok ∅ N t) :
      |(lawOnBoards n P P.weak θ).E (eval t) - (lawOnBoards n P P.strong θ).E (eval t)| ≤
        4/(n:ℝ)^3 := by
    rw [onBoards,onBoards]
    refine (hybrid P ht hs H.radius H.short rfl H.pos H.small ?_).trans
      (Posterior.Records.tail (by linarith) (Nat.le_ceil _))
    apply (exp_le_exp.mpr _).trans (exp_log hn0).le
    apply le_trans _ growth
    have := H.pos
    gcongr
    exact Nat.floor_le full
  have h := relaxed le _ _ hs weak strong close alg
  have b : 4/(n:ℝ)^3 ≤ 1/100 := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^3)).mpr
    have hn3 := pow_le_pow_left₀ (show (0:ℝ) ≤ 10 by norm_num) hn 3
    linarith
  have hq : (1:ℝ)/10 ≤ price N * Q := by linarith
  unfold price at hq
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hq
  have hfloor : R < (N:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

#print axioms multiset
#print axioms finite
end
end Matched.Center