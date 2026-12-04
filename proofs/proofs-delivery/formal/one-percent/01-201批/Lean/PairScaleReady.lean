import PairScale
import PairScaleLimit
import GuardReplay

/-! The cofinal parameter witness and the exact residual error terms used in
the finite hard-board experiment. The solver may choose any near-linear cost
function, including different budgets at each dimension. -/
namespace Paper01.PairScaleReady
open PairScale Filter
open scoped Topology

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

noncomputable def density (N : ℕ) : ℝ :=
  (n N : ℝ) * Real.exp (-(g N : ℝ)/(2*(d N:ℝ)^2))

noncomputable def mass (N : ℕ) : ℝ :=
  (g N:ℝ)/((m N:ℝ)*(99*(1/(d N:ℝ))/(2*100^2)))

theorem antitone (N : ℕ) (hN : 2≤N) {a b : ℕ} (h : a≤b) (hb : b≤99) :
    t N b ≤ t N a := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · rfl
    · exact (bounds hN b (by omega)).2.2.2.le.trans (ih (by omega) (by omega))

theorem guard_sizes (N j : ℕ) : GuardReplay.sizes (t N 0) (t N) j = t N j := by
  cases j <;> rfl

theorem core_inside {N : ℕ} (hN : 2≤N) : t N 0 < n N := by
  change N^4948 < N^4950
  apply Nat.pow_lt_pow_right hN (by decide)

theorem density_eq {N : ℕ} (hN : 2≤N) :
    density N = (N:ℝ)^4950 * Real.exp (-(N:ℝ)^198/2) := by
  rw [density, n, Nat.cast_pow, ← density_ratio hN]
  congr 2
  ring

theorem chernoff_le {N : ℕ} (hN : 2≤N) :
    (n N:ℝ)*Real.exp (-(g N:ℝ)/(8*(d N:ℝ))) ≤ density N := by
  have hd : 4 ≤ d N := by
    calc
      4 ≤ N^2 := by simpa using Nat.pow_le_pow_left hN 2
      _ ≤ _ := pow_le_pow_right' (by omega : 1≤N) (by decide : 2≤297)
  have hd' : (4:ℝ) ≤ d N := by exact_mod_cast hd
  have dp : (0:ℝ)<d N := by linarith
  have hd2 : 4*(d N:ℝ) ≤ (d N:ℝ)^2 := by nlinarith
  have frac : (g N:ℝ)/(d N:ℝ)^2/2 ≤ (g N:ℝ)/(8*(d N:ℝ)) := by
    rw [div_div]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) dp)
    linarith
  unfold density
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  rw [neg_div, neg_div, neg_le_neg_iff]
  simpa only [div_div, mul_comm (2:ℝ)] using frac

theorem mass_eq {N : ℕ} (hN : 2≤N) :
    mass N = (20000/99:ℝ)/(N:ℝ)^198 := by
  have ratio := mass_ratio hN
  unfold mass
  calc
    _ = (20000/99:ℝ)*(((g N:ℝ)*(d N:ℝ))/(m N:ℝ)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
      ring
    _ = _ := by rw [ratio]; ring

/-- Even an arbitrary fixed multiplicative loss in the finite collision
analysis is harmless: the witness can be chosen beyond any desired index. -/
theorem choose_any (q : ℕ→ℝ) (hq : NearModel.NearLinear q) (C : ℝ) (hC : 0≤C) (M : ℕ) :
    ∃ N : ℕ, 2≤N ∧ M≤N ∧
      (⌈12*q (n N)⌉₊:ℝ)*(C*atom N) + density N + mass N < 1/12 := by
  have eps : (0:ℝ) < 1/100 := by norm_num
  have small := (PairScaleLimit.collision_tendsto hq C hC).eventually_lt_const eps
  have other := PairScaleLimit.small_errors hq (1/100) eps
  have joined : ∀ᶠ N : ℕ in atTop, 2≤N ∧ M≤N ∧
      (⌈12*q (n N)⌉₊:ℝ)*(C*atom N) + density N + mass N < 1/12 := by
    filter_upwards [small,other,eventually_ge_atTop (2:ℕ),eventually_ge_atTop M]
      with N h1 hrest h2 hM
    obtain ⟨_,h3,h4⟩ := hrest
    have h1' : (⌈12*q (n N)⌉₊:ℝ)*(C*atom N) < 1/100 := by
      simpa only [n, atom, Nat.cast_pow, mul_one_div] using h1
    have hd := (density_eq h2).trans_lt h3
    have hm := (mass_eq h2).trans_lt h4
    exact ⟨h2,hM,by linarith⟩
  exact joined.exists

theorem choose (q : ℕ→ℝ) (hq : NearModel.NearLinear q) :
    ∃ N : ℕ, 2≤N ∧
      (⌈12*q (n N)⌉₊:ℝ)*envelope N + density N + mass N < 1/12 := by
  obtain ⟨N,hN,_,h⟩ := choose_any q hq 201 (by norm_num) 0
  exact ⟨N,hN,h⟩

#print axioms choose_any
#print axioms choose
end Paper01.PairScaleReady
