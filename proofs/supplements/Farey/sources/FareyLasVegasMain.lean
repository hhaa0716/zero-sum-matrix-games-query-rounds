import FareyLasVegas
import FareyLasVegasLimits

/-! Assemble the all-tape exact query rule and its asymptotics. -/
namespace Paper01.FareyLasVegas
open Filter
open scoped Topology Asymptotics
noncomputable section

private theorem raiseFee {n D R : ℕ} [NeZero n] {q q' : ℝ}
    (alg : ExactAlgorithm n D R q) (hq : q ≤ q') : ExactAlgorithm n D R q' := by
  obtain ⟨Ω,f,i,b,ask,out,hr,run⟩ := alg
  refine ⟨Ω,f,i,b,ask,out,hr,?_⟩
  intro A hA
  obtain ⟨path,fee⟩ := run A hA
  exact ⟨path,fee.trans hq⟩

/-- For growing public caps with D²=o(log n), the same explicit batch
sequence has leading coefficient 2 and, eventually, meets *each* chosen
positive budget coefficient on every bounded rational input. -/
theorem leading (D : ℕ → ℕ) (hg : Tendsto D atTop atTop)
    (hd : (fun n => (D n:ℝ)^2) =o[atTop] (fun n : ℕ => Real.log n)) :
    ∃ R : ℕ → ℕ, Tendsto (fun n => (R n:ℝ)/(K (D n):ℝ)) atTop (𝓝 2) ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
        ExactAlgorithm n (D n) (R n) (C*((n:ℝ)*(Real.log n)^3)) := by
  let k (n : ℕ) := K (D n)
  have d2 := hg.eventually_ge_atTop 2
  have kg : Tendsto (fun n => (k n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hg)
    filter_upwards [d2] with n hn
    change (D n:ℝ) ≤ (K (D n):ℝ)
    exact_mod_cast (Nat.le_mul_of_pos_right (D n) (by omega : 0 < D n - 1))
  have maj : (fun n => (k n:ℝ)) =O[atTop] (fun n => (D n:ℝ)^2) := by
    apply Asymptotics.IsBigO.of_bound'
    apply Filter.Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    exact_mod_cast (show k n ≤ (D n)^2 by
      simpa only [k,K,pow_two] using Nat.mul_le_mul_left (D n) (Nat.sub_le (D n) 1))
  have rates := FareyLasVegasLimits.coefficients kg (maj.trans_isLittleO hd)
  refine ⟨FareyLasVegasLimits.batches k,rates.1,?_⟩
  intro C hC
  filter_upwards [rates.2.2 C hC,d2] with n h hn
  intro nz
  exact raiseFee (margin n (D n) hn h.1 h.2.1) h.2.2

#print axioms leading
end
end Paper01.FareyLasVegas
