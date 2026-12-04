import DenseCounts
import DenseConfidence

/-! Explicit query allowance of the dense multigroup schedule. The four
integer counts per inner step are those sufficient for the sampling lemmas.
The allowance includes early-stopped runs by charging the full schedule. -/
namespace Paper01.Upper.DenseSchedule

open Paper01.DrawCounts Paper01.Upper.DenseCounts Paper01.Upper.DenseConfidence
open Paper01.Upper.StageBudget Finset

noncomputable def inner (κ : ℝ) (j : ℕ) := ⌈Real.sqrt (κ/tolerance j)⌉₊

noncomputable def queryStage (n H : ℕ) (a κ ξ : ℝ) (j : ℕ) : ℕ :=
  let T := inner κ j
  let δ := tolerance j / (16*(H+1:ℝ))
  let η := (n:ℝ)^(-a) / T
  let D := (2:ℝ)^clippingExponent n a
  let k := netSize n δ
  n*T*(columnDraws n k D δ ξ + H*rowDraws n k η ξ + 2*empiricalDraws n δ ξ)

noncomputable def stageCoefficient (H : ℕ) (κ : ℝ) : ℝ :=
  let P := 16*((H:ℝ)+1)
  let V := Real.sqrt κ + 1
  V * (cCoeff P + (H:ℝ)*rCoeff P V + 2*eCoeff P)

theorem stageCost (n H : ℕ) {a κ s : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hκ : 0 ≤ κ) (hs : 0 < s) (hs1 : s < 1) (j : ℕ) :
    let C := eventCoefficient H κ
    let L := normalizedLogs n s C
    (queryStage n H a κ (xi C s) j:ℝ) ≤
      (stageCoefficient H κ * (n:ℝ)^(1+a) * L^2) * (tolerance j)⁻¹ ^ (7/2:ℝ) := by
  let U : ℝ := (n:ℝ)^a
  let P : ℝ := 16*((H:ℝ)+1)
  let V : ℝ := Real.sqrt κ + 1
  let e := tolerance j
  let X := (Real.sqrt e)⁻¹
  let T := inner κ j
  let δ := e / P
  let η := (n:ℝ)^(-a) / T
  let D : ℝ := (2:ℝ)^clippingExponent n a
  let C := eventCoefficient H κ
  let ξ := xi C s
  let L := normalizedLogs n s C
  let k := netSize n δ
  change (queryStage n H a κ ξ j:ℝ) ≤ (stageCoefficient H κ * (n:ℝ)^(1+a)*L^2)*e⁻¹^(7/2:ℝ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hu : 1 ≤ U := Real.one_le_rpow hn' ha
  have hx : 1 ≤ X := inv_sqrt_one_le j
  have hp : 0 < P := by dsimp [P]; positivity
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have he : 0 < e := div_pos (width_pos j) (by norm_num)
  have hdi : δ⁻¹ = P*X^2 := by
    dsimp only [δ, X]
    rw [inv_div, inv_pow, Real.sq_sqrt he.le, div_eq_mul_inv]
  have hη : η⁻¹ = U*T := by
    dsimp only [η,U]; rw [inv_div, Real.rpow_neg hn0.le, div_inv_eq_mul, mul_comm]
  have hT : (T:ℝ) ≤ V*X := by
    have h := trialBatches_le 0 1 hκ j
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv] at h
    simpa [trialBatches, inner, T, V, X, e] using h
  obtain ⟨hl, ln4, ln2, ln3, lnn, lξ⟩ := normalizedLogs_bounds hn' hs hs1.le (eventCoefficient_nonneg H κ)
  have hm := step_counts (n:=n) (T:=T) (D:=D) (δ:=δ) (η:=η) (ξ:=ξ) (X:=X)
    (U:=U) (L:=L) (P:=P) (V:=V) hx hu hl hp.le hv (div_pos he hp) hdi.le
    (by dsimp [D]; positivity) (clipping_factor_growth hn ha ha1)
    (by rw [hη]; positivity) hη.le hT ln4 ln2 ln3 lnn hn lξ
  obtain ⟨hc,hr,hh⟩ := hm
  have hX0 := zero_le_one.trans hx
  have hU0 := zero_le_one.trans hu
  have hL0 := zero_le_one.trans hl
  have hrc : 0 ≤ rCoeff P V := by dsimp [rCoeff,kCoeff]; positivity
  have hec : 0 ≤ eCoeff P := by dsimp [eCoeff]; positivity
  have hcc : 0 ≤ cCoeff P := by dsimp [cCoeff,kCoeff]; positivity
  have rpad : U*X^5*L^2 ≤ U*X^6*L^2 := by
    gcongr
    decide
  have epad : X^4*L ≤ U*X^6*L^2 := by
    calc
      _ = 1*X^4*L^1 := by ring
      _ ≤ _ := by
        apply mul_le_mul (mul_le_mul hu (pow_le_pow_right₀ hx (by decide : 4 ≤ 6))
            (by positivity) hU0) (pow_le_pow_right₀ hl (by decide : 1 ≤ 2))
            (by positivity) (by positivity)
  let coeff := cCoeff P + (H:ℝ)*rCoeff P V + 2*eCoeff P
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hstep :
      (columnDraws n k D δ ξ:ℝ) + H*(rowDraws n k η ξ:ℝ) + 2*(empiricalDraws n δ ξ:ℝ) ≤
      coeff*(U*X^6*L^2) := by
    calc
      _ ≤ cCoeff P*(U*X^6*L^2) + H*(rCoeff P V*(U*X^6*L^2)) + 2*(eCoeff P*(U*X^6*L^2)) :=
        add_le_add (add_le_add hc (mul_le_mul_of_nonneg_left (hr.trans
          (mul_le_mul_of_nonneg_left rpad hrc)) (by positivity)))
          (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left epad hec)) (by norm_num))
      _ = _ := by dsimp [coeff]; ring
  have hpow : e⁻¹^(7/2:ℝ) = X^7 := by
    rw [show (7/2:ℝ) = (1/2:ℝ)*((7:ℕ):ℝ) by norm_num, Real.rpow_mul (inv_nonneg.mpr he.le),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  change ((n*T*(columnDraws n k D δ ξ + H*rowDraws n k η ξ + 2*empiricalDraws n δ ξ):ℕ):ℝ) ≤ _
  push_cast
  calc
    _ ≤ ((n:ℝ)*(V*X))*(coeff*(U*X^6*L^2)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hT hn0.le) hstep (by positivity) (by positivity)
    _ = _ := by
      rw [hpow,Real.rpow_add hn0,Real.rpow_one]
      change _ = (V*coeff*((n:ℝ)*U)*L^2)*X^7
      ring

/-- Coefficient independent of dimension and precision once a (hence the
group cutoff H and the step-size constant κ) has been fixed. -/
noncomputable def queryCoefficient (H : ℕ) (κ : ℝ) : ℝ :=
  let C := eventCoefficient H κ
  let b := (8/5:ℝ)^(7/2:ℝ)
  stageCoefficient H κ * (2+(2*Real.log (6*(C+1))+1))^2 * (b/(b-1)) * (8:ℝ)^(7/2:ℝ)

/-- §5, uncapped scheduled query bound at all positive dimensions and
precisions. Each charged line is conservatively counted as n entries. -/
theorem grouped_query_budget (n H : ℕ) {a κ s : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hκ : 0 ≤ κ) (hs : 0 < s) (hs1 : s < 1) :
    let ξ := xi (eventCoefficient H κ) s
    (∑ j ∈ range (stages s hs), (queryStage n H a κ ξ j : ℝ)) ≤
      queryCoefficient H κ * (n:ℝ)^(1+a) * s^(-(7/2:ℝ)) * (Real.log (2*(n:ℝ)/s))^2 := by
  let C := eventCoefficient H κ
  let L := normalizedLogs n s C
  have nonneg : 0 ≤ stageCoefficient H κ := by
    dsimp [stageCoefficient,cCoeff,rCoeff,eCoeff,kCoeff]; positivity
  let cost := fun j => (queryStage n H a κ (xi C s) j : ℝ)
  have h := total_budget (p := (7/2:ℝ)) (C := stageCoefficient H κ*(n:ℝ)^(1+a)*L^2)
    hs hs1 (by norm_num) (by positivity) cost (fun j _ => stageCost n H hn ha ha1 hκ hs hs1 j)
  refine h.trans_eq ?_
  dsimp only [queryCoefficient, L, normalizedLogs,C]
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 8) hs.le, Real.rpow_neg hs.le]
  ring

#print axioms grouped_query_budget

/-- A run reads each previously unseen cell at most once. Its set of
distinct queries is bounded by both the board size and the full nominal
schedule (even if it stops earlier). Here H and κ are *exactly* the
paper's choices, so the sole implicit constant depends only on a. -/
theorem capped_grouped_query_budget {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    let H := ⌈1/a⌉₊+1
    let κ := 2*(H:ℝ)*(8/a)
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (s : ℝ) (hs : 0 < s), 1 ≤ n → s < 1 →
      ∀ cells : Finset (Fin n × Fin n),
        (cells.card:ℝ) ≤ ∑ j ∈ range (stages s hs),
          (queryStage n H a κ (xi (eventCoefficient H κ) s) j : ℝ) →
        (cells.card:ℝ) ≤ K * min ((n:ℝ)^2)
          ((n:ℝ)^(1+a)*s^(-(7/2:ℝ))*(Real.log (2*(n:ℝ)/s))^2) := by
  let H := ⌈1/a⌉₊+1
  let κ := 2*(H:ℝ)*(8/a)
  let K := max 1 (queryCoefficient H κ)
  have hK : 1 ≤ K := le_max_left .. 
  refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
  intro n s hs hn hsmall cells issued
  let f := (n:ℝ)^(1+a)*s^(-(7/2:ℝ))*(Real.log (2*(n:ℝ)/s))^2
  change (cells.card:ℝ) ≤ K*min ((n:ℝ)^2) f
  have hboard : (cells.card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show cells.card ≤ n^2 from by simpa [pow_two] using Finset.card_le_univ cells)
  have h0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hq := issued.trans (grouped_query_budget n H hn ha.le ha1.le h0 hs hsmall)
  have hq' : (cells.card:ℝ) ≤ queryCoefficient H κ * f := by
    simpa only [f,mul_assoc] using hq
  by_cases small : (n:ℝ)^2 ≤ f
  · rw [min_eq_left small]
    exact hboard.trans (le_mul_of_one_le_left (sq_nonneg _) hK)
  · rw [min_eq_right (le_of_not_ge small)]
    exact hq'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by dsimp [f]; positivity))

#print axioms capped_grouped_query_budget

end Paper01.Upper.DenseSchedule
