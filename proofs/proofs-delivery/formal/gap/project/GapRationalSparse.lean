import GapRationalProtocol
import GapRationalSparseGeometry
import GapRationalScale
import GapGameDenominator

/-! A single rule (for given public width and accuracy) recovers the exact
binary game value when either player has a small optimal support. The same
decoder handles a near-optimal support with the stated additive loss. -/
namespace Paper01.GapRationalSparse
open ValueQueryModel GapRationalReadout GapRationalProtocol GapRationalSparseGeometry
open MeasureTheory Filter Adaptive PathCollision BinaryReduction.WholeWindow
open scoped Classical
noncomputable section

private theorem fraction_of {D p q : ℕ} {r : ℝ} (hq : 0 < q) (cap : q ≤ D)
    (eq : r=(p:ℝ)/q) : BoundedFraction D r := by
  refine ⟨(p:ℤ),q,hq,cap,?_⟩
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  simpa [eq] using div_mul_cancel₀ (p:ℝ) pos.ne'

theorem promise_of_sparse {n w : ℕ} [NeZero n] [NeZero w] {s : ℝ}
    (A : MatrixInput n) (hA : Allowed .binary A)
    (good : SparseSide (fun i j => (A i j:ℝ)) w (s/2)) :
    Promise n (w+1).factorial s A := by
  classical
  rcases good with ⟨lab,x,cand⟩ | ⟨lab,y,cand⟩
  · let B k j := A (lab k) j
    obtain ⟨p,q,hq,_,cap,eq⟩ := GapGameDenominator.rational B (fun k j => hA (lab k) j)
    obtain ⟨lo,hi⟩ := row_bracket lab x cand
    let r := Upper.IntervalSolver.gameValue (fun k j => (B k j : ℝ))
    change val A - s/2 ≤ r at lo
    change r ≤ val A at hi
    refine ⟨r,fraction_of hq cap eq,?_⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · let B (k : Fin w) (i : Fin n) := 1-A i (lab k)
    have bin k i : B k i = 0 ∨ B k i = 1 := by
      rcases hA i (lab k) with h|h <;> simp [B,h]
    obtain ⟨p,q,hq,_,cap,eq⟩ := GapGameDenominator.rational B bin
    have eqB : (fun k i => ((B k i):ℝ)) = (fun k i => 1-(A i (lab k):ℝ)) := by
      funext k i; simp [B]
    rw [eqB] at eq
    obtain ⟨lo,hi⟩ := column_bracket (A := fun i j => (A i j:ℝ)) (η := s/2) lab y cand
    let r := Upper.IntervalSolver.gameValue (fun k i => 1-(A i (lab k):ℝ))
    have frac : BoundedFraction (w+1).factorial r := fraction_of hq cap eq
    obtain ⟨a,b,hb,le,eqr⟩ := frac
    refine ⟨1-r,⟨(b:ℤ)-a,b,hb,le,?_⟩,?_⟩
    · push_cast
      rw [sub_mul,one_mul,eqr]
    · change 1-val A - s/2 ≤ r at lo
      change r ≤ 1-val A at hi
      exact abs_le.mpr ⟨by linarith,by linarith⟩

def Available (n w : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) : Prop :=
        ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
          ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
            ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ),
            ∀ A, Allowed .binary A →
              (∀ z, queryCount (observe ask R A z) ≤ Q) ∧
              (SparseSide (fun i j => (A i j:ℝ)) w (s/2) →
                Upper.SparseMatching.Performance μ ask R A Q
                  {z | |out z (observe ask R A z)-val A| ≤ s/2})

/-- `s=0` certifies exact estimation for an unknown optimal support.
Neither the labels nor the player nor the payoff table enters the public rule. -/
theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 0 < w → ∀ s : ℝ, s ≤ precision (w+1).factorial →
      ∃ R Q : ℕ, (∀ [NeZero n], Available n w s R Q) ∧
        (R:ℝ) ≤ 8200*((w+1).factorial:ℝ)^2 ∧
        (Q:ℝ) ≤ min ((n:ℝ)^2) (98400*n*Real.log n*((w+1).factorial:ℝ)^4) := by
  filter_upwards [GapRationalProtocol.uniform] with n alg
  intro w hw s hs
  let _ : NeZero w := ⟨Nat.ne_of_gt hw⟩
  obtain ⟨R,Q,run,hR,hQ⟩ := alg _ (Nat.factorial_pos _) s hs
  refine ⟨R,Q,?_,hR,hQ⟩
  intro _
  obtain ⟨Ω,m,μ,prob,ask,out,valid⟩ := run
  refine ⟨Ω,m,μ,prob,ask,out,?_⟩
  intro A hA
  exact ⟨(valid A hA).1,fun h => (valid A hA).2 (promise_of_sparse A hA h)⟩

/-- An explicit growing-width regime in which exact estimation needs
at most a square root of the general log-batch upper bound. -/
theorem growing_exact :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 0 < w →
      4*((w+1:ℕ):ℝ)^2 ≤ Real.log (Real.log n) →
      ∃ R Q : ℕ, (∀ [NeZero n], Available n w 0 R Q) ∧
        (R:ℝ) ≤ 8200*Real.sqrt (Real.log n) ∧
        (Q:ℝ) ≤ min ((n:ℝ)^2) (98400*n*(Real.log n)^2) := by
  filter_upwards [uniform,eventually_ge_atTop 2] with n alg hn
  intro w hw small
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  obtain ⟨hs,hp⟩ := GapRationalScale.consequences (Nat.succ_pos w) hln small
  obtain ⟨R,Q,run,hR,hQ⟩ := alg w hw 0 (precision_pos (Nat.factorial_pos _)).le
  refine ⟨R,Q,run,hR.trans ?_,hQ.trans (min_le_min_left _ ?_)⟩
  · gcongr
  · calc
      _ ≤ 98400*n*Real.log n*Real.log n := by gcongr
      _ = _ := by ring

#print axioms promise_of_sparse
#print axioms uniform
#print axioms growing_exact
end
end Paper01.GapRationalSparse
