import R5Supply
import R5Charges

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k l D : ℕ} {s e q g B H f y : ℝ}

theorem Settings.assembled [NeZero n]
    (p : Settings n T (10^7) H q y) (st : Staged n T (size n T))
    (seed : Seeding n T (size n T) ⌈H⌉₊ H (1/32))
    (small : (T:ℝ)*stageRisk n (size n T) ≤ 1/32) :
    PilotC n T (size n T) (slots n) ⌈H⌉₊ (reviews n T (10^7)) (brief n T (10^7) y)
      (period n T y) H (1/32) (rapid n T (10^7) y) q p.custom := by
  refine ⟨st,seed,by unfold period;omega,p.growth,p.rare,p.counters.1,p.counters.2,p.space,p.exact_cap,?_⟩
  obtain ⟨a,b,c,_⟩ := p.small_cost
  obtain ⟨d,g,h,i⟩ := p.slow_price
  have j := p.high_cost.2.2.2
  have k := p.pass_cost
  obtain ⟨l,m⟩ := p.rapid_price
  have t := p.rapid_tail
  have pm : p.custom.m = p.tune.m := rfl
  have pd : p.custom.d = p.tune.d := rfl
  have pp : p.custom.P = p.tune.P := rfl
  have pl : p.custom.L = p.tune.L := rfl
  rw [pm,pd,pp,pl]
  rw [pl] at m
  rw [pm] at i
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^7 by norm_num)
  linear_combination (norm := ring_nf) a + b + c + d + g + h + i + j + 2*k + l + m + t + (10:ℝ)^7*small
  norm_num

/-- All numerical parameters, with the actual query multiplier q and the
literal count of synchronised long and short reviews. -/
theorem parametersC :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (s q : ℝ),
    2*log (log n)/log n ≤ s → s<1/2 → C*(1/s^2) ≤ q → q ≤ n →
      let T := time s
      let K := size n T
      ∃ (N m k l D : ℕ) (H e f : ℝ) (p : Tuning T),
        0 ≤ H ∧ PilotC n T K N m k l D H e f q p ∧
        (cycle T k l D:ℝ) ≤ C*(depth n q:ℝ)/s ∧ 10/(T:ℝ) ≤ s/4 := by
  refine ⟨10^21,by norm_num,?_⟩
  filter_upwards [settings] with n h
  intro _ s q hs hs1 hq hn
  obtain ⟨st,seed,small,sp,y,p⟩ := h s q hs hs1 hq hn
  exact ⟨_,_,_,_,_,_,_,_,_,by positivity,p.assembled st seed small,rounds_actual p sp hs1⟩

#print axioms Settings.assembled
#print axioms parametersC
end
end Review.Fine

