import SingleLog.CumulativeScan

/-! The bounded-error single-log result can keep the original rounded
trajectory on every tape. The whole-table price of repairing a crossing
and the coupling of future corrected states are unnecessary for this
variant. Both failure tests below are evaluated on the same raw run. -/
namespace Paper01.SingleLog.RawMean
open Finset RectangleRun CumulativeScan RectangleMean Area
open scoped BigOperators
noncomputable section
variable {Ω : Type} [Fintype Ω] {n T K : ℕ} {W D Y : Type}

private theorem mono {p f g : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (h : ∀ w, f w ≤ g w) :
    mean p f ≤ mean p g := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (hp w)

private theorem add (p f g : Ω → ℝ) :
    mean p (fun w => f w + g w) = mean p f + mean p g := by
  simp [mean, mul_add, sum_add_distrib]

private theorem const {p : Ω → ℝ} (h : ∑ w, p w = 1) (c : ℝ) :
    mean p (fun _ => c) = c := by simp [mean, ← sum_mul, h]

private theorem scale (p f : Ω → ℝ) (c : ℝ) :
    mean p (fun w => c * f w) = c * mean p f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun w _ => by ring

/-- The untruncated cost is the original model's actual transcript
queryCount. The row and column moments are those of the scanner's two
actual cumulative sets on the fixed input. -/
theorem expected_raw (law : Ω → ℝ) (t d : ℕ)
    (F : Ω → Local n T K (seedSize n d) W Y) (A : Table n)
    (hn : 0<n) (hd : 0<d) (hKt : K*t≤d) (hp : ∀ w, 0≤law w) (hprob : ∑ w, law w = 1)
    (rMoment : mean law (fun w => (((F w).algorithm.stage A t).rowViol.card:ℝ)^2) ≤ 2*n*d)
    (cMoment : mean law (fun w => (((F w).algorithm.stage A t).colViol.card:ℝ)^2) ≤ 2*n*d) :
    mean law (fun w => (paid (F w).algorithm A t : ℝ)) ≤ 14*n*d := by
  let r (w : Ω) : ℝ := ((F w).algorithm.stage A t).rowViol.card
  let c (w : Ω) : ℝ := ((F w).algorithm.stage A t).colViol.card
  let m : ℝ := seedSize n d
  have area := expected_last_area (m:=m) (a:=r) (b:=c) hp hprob rMoment cMoment
    (initial_sample_square hn hd)
  have point (w : Ω) : (paid (F w).algorithm A t:ℝ) ≤ (m+r w)*(m+c w)+2*n*d := by
    rw [paid_eq_distinct]
    have h := (F w).raw_bill A t
    have scan : 2*n*K*t ≤ 2*n*d := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*n) hKt
    dsimp only [m,r,c]
    exact_mod_cast h.trans (Nat.add_le_add_left scan _)
  have bound := mono hp point
  rw [add, const hprob] at bound
  linarith

/-- Affordability and crossing are tested on the same raw run. The
constant 14/45 is kept here since the simpler Markov bound 1/3 would
leave no explicit probability for the second failure mode. -/
theorem joint_raw (law : Ω → ℝ) (F : Ω → Algorithm n W D Y) (A : Table n) (t d : ℕ)
    (bad : Ω → Prop) [DecidablePred bad]
    (hn : 0<n) (hd : 0<d) (hp : ∀ w, 0≤law w) (hprob : ∑ w, law w = 1)
    (cost : mean law (fun w => (paid (F w) A t:ℝ)) ≤ 14*n*d)
    (rare : mean law (fun w => if bad w then 1 else 0) ≤ 1/64) :
    mean law (fun w => if min (n*n) (45*n*d) < paid (F w) A t then 1 else 0) ≤ 14/45 ∧
      (2:ℝ)/3 ≤ mean law (fun w =>
        if paid (F w) A t ≤ min (n*n) (45*n*d) ∧ ¬bad w then 1 else 0) := by
  let q := min (n*n) (45*n*d)
  let bill w := paid (F w) A t
  let exceeds (w : Ω) : ℝ := if q < bill w then 1 else 0
  let cross (w : Ω) : ℝ := if bad w then 1 else 0
  let joint (w : Ω) : ℝ := if bill w ≤ q ∧ ¬bad w then 1 else 0
  have whole (w : Ω) : bill w ≤ n*n := by
    dsimp [bill]
    rw [paid_eq_distinct]
    simpa only [Protocol.distinct, Fintype.card_prod, Fintype.card_fin] using
      card_le_univ ((range (2*t+1)).biUnion ((F w).batch A))
  have point (w : Ω) : (45*(n:ℝ)*d)*exceeds w ≤ (bill w:ℝ) := by
    by_cases h : q < bill w
    · have big : 45*n*d < bill w := by
        exact (min_lt_iff.mp h).resolve_left (not_lt_of_ge (whole w))
      simpa [exceeds,h] using (show (45:ℝ)*n*d ≤ bill w by exact_mod_cast big.le)
    · simp [exceeds,h]
  have hh := mono hp point
  rw [scale] at hh
  have pos : (0:ℝ) < n*d := by positivity
  have trunc : mean law exceeds ≤ 14/45 := by
    apply (mul_le_mul_iff_of_pos_right pos).mp
    change _ ≤ _ at cost
    dsimp only [bill] at hh
    nlinarith only [hh,cost]
  have cover (w : Ω) : (1:ℝ) ≤ joint w + exceeds w + cross w := by
    by_cases a : bill w ≤ q <;> by_cases b : bad w <;>
      simp [joint,exceeds,cross,a,b,show (q < bill w) ↔ ¬bill w ≤ q from lt_iff_not_ge]
  have all := mono hp cover
  rw [const hprob,add,add] at all
  exact ⟨trunc,by change _ ≤ mean law joint; change mean law cross ≤ _ at rare; linarith⟩

#print axioms expected_raw
#print axioms joint_raw
end
end Paper01.SingleLog.RawMean
