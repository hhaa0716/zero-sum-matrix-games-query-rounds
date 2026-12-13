import R5Margins

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}


theorem low_square (r : ready n) (hs : 2*log (log n)/log n ≤ s)
    (hC : C ≤ log (log n)) :
    C*(1/s^2)*log (log n) ≤ (log n)^2 := by
  have N : 1200 ≤ log (n:ℝ) := by linarith [r.1]
  have xp : 0 < log (n:ℝ) := by linarith
  have x := r.2.2.1
  have v := (div_le_iff₀ xp).mp hs
  have sp := (base_conditions N hs).1
  have sq := pow_le_pow_left₀ (by linarith : 0≤2*log (log n)) v 2
  field_simp
  linarith only [sq,mul_le_mul_of_nonneg_right hC (by linarith : 0≤log (log n)),
    sq_nonneg (log (log (n:ℝ)))]

theorem price_cap (r : ready n) (hs : 2*log (log n)/log n ≤ s)
    (qp : 0<q) (h : q ≤ (log n)^2) :
    alpha n q ≤ s ∧ q ≤ n*s^2/1000 := by
  have N : 1200 ≤ log (n:ℝ) := by linarith [r.1]
  have xp : 0 < log (n:ℝ) := by linarith
  have np : 0<(n:ℝ) := by linarith [r.2.1]
  have x := r.2.2.1
  have v := (div_le_iff₀ xp).mp hs
  obtain ⟨sp,k,_⟩ := base_conditions N hs
  have sq := pow_le_pow_left₀ zero_le_one k 2
  refine ⟨(div_le_iff₀ xp).mpr ?_,h.trans ?_⟩
  · have a := log_le_log qp h
    rw [log_pow] at a;push_cast at a;linarith
  have u : (log (n:ℝ))^5 ≤ n := by
    rw [←log_le_log_iff (by positivity) np,log_pow]
    push_cast
    nlinarith only [x,logs_small x xp,sq_nonneg (log (log (n:ℝ)))]
  have w : 1000*(log n)^4 ≤ n := by
    linarith only [u,mul_le_mul_of_nonneg_right (show 1000 ≤ log (n:ℝ) by linarith)
      (by positivity : 0≤(log (n:ℝ))^4)]
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg s),
    mul_le_mul_of_nonneg_right sq (sq_nonneg (log (n:ℝ)))]

theorem high_cap (r : ready n) (hs : 3*log (log n)/log n ≤ s)
    (c : 1≤C) (hC : C ≤ log (log n)) :
    1/s^2 ≤ highPrice C n s ∧ alpha n (highPrice C n s) ≤ s := by
  have N : 1200 ≤ log (n:ℝ) := by linarith [r.1]
  have xp : 0 < log (n:ℝ) := by linarith
  have x := r.2.2.1
  have a := (div_le_iff₀ xp).mp hs
  have hs1 : 2*log (log n)/log n ≤ s := (div_le_iff₀ xp).mpr (by linarith)
  have sp := (base_conditions N hs1).1
  have b : 1/s^2 ≤ highPrice C n s := by
    have e : 1≤C*log n*log (log n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c (by linarith)) (by linarith)
    unfold highPrice
    linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0≤1/s^2)]
  have u : highPrice C n s ≤ (log n)^3 := by
    unfold highPrice
    linarith only [mul_le_mul_of_nonneg_right (low_square r hs1 hC) xp.le]
  refine ⟨b,(div_le_iff₀ xp).mpr ?_⟩
  have y := log_le_log (lt_of_lt_of_le (by positivity) b) u
  rw [log_pow] at y;push_cast at y;linarith

#print axioms low_square
#print axioms price_cap
#print axioms high_cap

end
end RoundBudget

