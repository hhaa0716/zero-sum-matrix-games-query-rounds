import FrontRatesAll

/-! Inversion of the finite layered obstruction at a fixed batch multiplier.
The precision threshold in the eventual statement depends on that multiplier. -/
namespace Paper01.FrontFineDeadline

open MeasureTheory BinaryReduction.WholeWindow
open scoped Topology
universe u
noncomputable section

/-- An explicit finite-precision test for a prescribed number of layers. -/
theorem necessary (t : Task) {K s a : ℝ} (hK : 0<K) (hs : 0<s) (L : ℕ)
    (hL : 2≤L) (fine : 2*(K/L+Real.sqrt s)*(K+(L+1)*Real.sqrt s)<1)
    (R : ℕ) (deadline : (R:ℝ)≤K/Real.sqrt s) (run : FrontRates.Feasible.{u} t a s R) :
    1/(L:ℝ) ≤ a := by
  by_contra! ha
  let h := R/L+1
  have hh : 0<h := Nat.zero_lt_succ _
  have hLr : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hr : 0<Real.sqrt s := Real.sqrt_pos.mpr hs
  have hn : ((R/L:ℕ):ℝ)*(L:ℝ) ≤ R := by exact_mod_cast Nat.div_mul_le_self R L
  have cap : (R:ℝ)*Real.sqrt s ≤ K := (le_div_iff₀ hr).mp deadline
  have quotient : ((R/L:ℕ):ℝ)*Real.sqrt s ≤ K/L := by
    apply (le_div_iff₀ hLr).mpr
    nlinarith only [cap, mul_le_mul_of_nonneg_right hn hr.le]
  have left : (h:ℝ)*Real.sqrt s ≤ K/L+Real.sqrt s := by dsimp [h]; push_cast; linarith
  have right : ((h:ℝ)*L+1)*Real.sqrt s ≤ K+(L+1)*Real.sqrt s := by
    nlinarith only [mul_le_mul_of_nonneg_right left hLr.le, div_mul_cancel₀ K hLr.ne']
  have hhr : 0<(h:ℝ) := by exact_mod_cast hh
  have gap : s<1/(2*(h:ℝ)*((h:ℝ)*L+1)) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have id : s*(2*(h:ℝ)*((h:ℝ)*L+1)) =
        2*((h:ℝ)*Real.sqrt s)*(((h:ℝ)*L+1)*Real.sqrt s) := by
      calc
        _ = (Real.sqrt s)^2*(2*(h:ℝ)*((h:ℝ)*L+1)) := by rw [Real.sq_sqrt hs.le]
        _ = _ := by ring
    rw [id]
    exact lt_of_le_of_lt (by gcongr) fine
  obtain ⟨Ω, spaces, μ, hp, q, budget, family⟩ := run
  let := spaces
  let := hp
  have imposs := FrontMain.step_all h L hh hL a s ha gap t R q budget μ family
  have stop : R < h*L := by
    simpa only [h, Nat.mul_comm L] using Nat.lt_mul_div_succ R (by omega : 0<L)
  exact (lt_asymm stop) imposs

/-- Every integer layer count strictly above twice the squared multiplier gives
a necessary exponent for every sufficiently small precision. -/
theorem eventually_necessary (t : Task) {K : ℝ} (hK : 0<K) (L : ℕ) (hL : 2≤L)
    (layer : 2*K^2 < (L:ℝ)) :
    ∃ s₀ : ℝ, 0<s₀ ∧ ∀ s : ℝ, 0<s → s<s₀ → ∀ (a : ℝ) (R : ℕ),
      (R:ℝ)≤K/Real.sqrt s → FrontRates.Feasible.{u} t a s R → 1/(L:ℝ)≤a := by
  let f : ℝ → ℝ := fun s => 2*(K/L+Real.sqrt s)*(K+(L+1)*Real.sqrt s)
  have cont : Continuous f := by dsimp [f]; fun_prop
  have hLr : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have start : f 0 < 1 := by
    dsimp [f]
    simp only [Real.sqrt_zero,mul_zero,add_zero]
    rw [show 2*(K/L)*K = 2*K^2/L by ring]
    exact (div_lt_iff₀ hLr).mpr (by simpa using layer)
  have nb := (isOpen_lt cont (continuous_const (y:=(1:ℝ)))).mem_nhds start
  obtain ⟨s₀, pos, within⟩ := Metric.mem_nhds_iff.mp nb
  refine ⟨s₀,pos,?_⟩
  intro s hs small a R deadline run
  apply necessary t hK hs L hL _ R deadline run
  apply within
  simpa only [Metric.mem_ball, Real.dist_eq,sub_zero, abs_of_pos hs] using small

/-- The strongest integer choice in the preceding test; the accuracy
threshold may depend on the fixed multiplier but not on the work exponent. -/
theorem floor_bound (t : Task) {K : ℝ} (hK : 1≤K) :
    ∃ s₀ : ℝ, 0<s₀ ∧ ∀ s : ℝ, 0<s → s<s₀ → ∀ (a : ℝ) (R : ℕ),
      (R:ℝ)≤K/Real.sqrt s → FrontRates.Feasible.{u} t a s R →
      1/((⌊2*K^2⌋₊:ℝ)+1) ≤ a := by
  have hpos : 0<K := by linarith
  have h2 : 1≤⌊2*K^2⌋₊ := (Nat.one_le_floor_iff _).mpr (by nlinarith [sq_nonneg (K-1)])
  simpa only [Nat.cast_add, Nat.cast_one] using
    eventually_necessary.{u} t hpos (⌊2*K^2⌋₊+1) (by omega)
      (by simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2*K^2))

end
end Paper01.FrontFineDeadline
