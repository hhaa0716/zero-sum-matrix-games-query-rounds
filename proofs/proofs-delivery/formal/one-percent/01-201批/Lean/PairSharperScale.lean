import PairScaleLimit

/-! Independent sharpened choice of integer sizes for the 99-layer family.
This file checks geometry and arithmetic. It does not instantiate the
finite-board experiment, which uses the other parameter choice. -/
namespace Paper01.PairSharperScale
open Filter
open scoped Topology
set_option exponentiation.threshold 11000
set_option maxRecDepth 20000

def dimension (N : ℕ) := N^4950
def colors (N : ℕ) := N^600
def largeRows (N : ℕ) := N^2000
def smallRows (N : ℕ) := N^1300
def terminal (N : ℕ) := N^1800
def width (N : ℕ) := N^4455
def size (N a : ℕ) := if a < 99 then N^(4950-5*(a+1)) else terminal N

/-- The unchanged finite experiment can use these integral sizes: the first
99 shrinkages are by N^5 and the terminal shrinkage is even greater. -/
theorem geometry {N : ℕ} (h : 2≤N) :
    (size N 0)*N^5 = dimension N ∧ size N 98 = width N ∧ size N 99 = terminal N ∧
    (∀ a<99, (size N (a+1))*N^5 ≤ size N a) ∧
    0 < smallRows N ∧ smallRows N ≤ largeRows N ∧ largeRows N ≤ dimension N ∧
    0 < terminal N ∧ 4 ≤ colors N ∧ 198 ≤ dimension N := by
  have h1 : 1≤N := by omega
  refine ⟨?_,rfl,rfl,?_,Nat.pow_pos (by omega),
    pow_le_pow_right' h1 (by decide : 1300≤2000),
    pow_le_pow_right' h1 (by decide : 2000≤4950),Nat.pow_pos (by omega),?_,?_⟩
  · change N^4945*N^5=N^4950
    rw [← pow_add]
  · intro a ha
    unfold size
    rw [if_pos ha]
    split_ifs with ha'
    · rw [←pow_add]; exact pow_le_pow_right' h1 (by omega)
    · unfold terminal
      rw [←pow_add]; exact pow_le_pow_right' h1 (by omega)
  · calc
      4 ≤ N^2 := (show 4≤2^2 by decide).trans (Nat.pow_le_pow_left h _)
      _ ≤ colors N := pow_le_pow_right' h1 (by decide : 2≤600)
  · calc
      198 ≤ N^8 := (show 198≤2^8 by decide).trans (Nat.pow_le_pow_left h _)
      _ ≤ dimension N := pow_le_pow_right' h1 (by decide : 8≤4950)

private theorem power_ratio {x : ℝ} (hx : 1≤x) {a b c : ℕ} (h : a+c≤b) :
    x^a/x^b ≤ 1/x^c := by
  have hp : 0<x := by linarith
  apply (div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)).mpr
  simpa only [←pow_add,one_mul] using (pow_le_pow_right₀ hx h)

theorem tails {N : ℕ} (h : 2≤N) :
    (largeRows N:ℝ)*(terminal N:ℝ)/((dimension N:ℝ)*width N) ≤
      1/((dimension N:ℝ)*(N:ℝ)^5) ∧
    1/((colors N:ℝ)*width N) ≤ 1/((dimension N:ℝ)*(N:ℝ)^5) ∧
    (smallRows N:ℝ)/((dimension N:ℝ)*terminal N) ≤
      1/((dimension N:ℝ)*(N:ℝ)^5) := by
  have hx : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  simp only [largeRows,terminal,dimension,width,colors,smallRows,Nat.cast_pow,←pow_add]
  exact ⟨power_ratio hx (by decide), by
    simpa only [pow_zero] using power_ratio hx (a:=0) (b:=600+4455) (c:=4950+5) (by decide),
    power_ratio hx (by decide)⟩

/-- The Hoeffding exponent is N^100, and the hidden-mass error is O(N^-100). -/
theorem residuals {N : ℕ} (h : 2≤N) :
    (smallRows N:ℝ)/(colors N:ℝ)^2 = (N:ℝ)^100 ∧
    ((smallRows N:ℝ)*(colors N:ℝ))/(largeRows N:ℝ) = 1/(N:ℝ)^100 := by
  have hp : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  simp only [smallRows,colors,largeRows,Nat.cast_pow,←pow_mul,←pow_add]
  exact ⟨(div_eq_iff (by positivity)).mpr (by rw [←pow_add]),
    (div_eq_div_iff (by positivity) (by positivity)).mpr (by rw [←pow_add,one_mul])⟩

theorem exponent (N : ℕ) :
    ((dimension N:ℝ))^(1+1/990:ℝ) = (dimension N:ℝ)*(N:ℝ)^5 := by
  rw [dimension, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg N),
    show ((4950:ℕ):ℝ)*(1+1/990) = (4955:ℕ) by norm_num,
    Real.rpow_natCast, ←pow_add]

private theorem direction : Tendsto (fun N : ℕ => (N:ℝ)^100) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N h
  exact le_self_pow₀ (by exact_mod_cast h) (by decide : 100≠0)

theorem density_tendsto :
    Tendsto (fun N : ℕ => (N:ℝ)^4950 * Real.exp (-(N:ℝ)^100/2)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 50 (1/2) (by norm_num)).comp direction
  apply squeeze_zero' _ _ h
  · filter_upwards with N; positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    dsimp only [Function.comp_apply]
    rw [show (50:ℝ) = (50:ℕ) by norm_num, Real.rpow_natCast, ←pow_mul]
    rw [show -(1/2:ℝ)*(N:ℝ)^100 = -(N:ℝ)^100/2 by ring]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast hN) (by decide : 4950 ≤ 100*50)) (Real.exp_pos _).le

/-- Numerical implication of an experiment with collision factor 201:
relative to n^(1+1/990), a fixed sufficiently small cost fraction gives
strictly less than the truncation slack 1/12, on all large bases N. -/
theorem admissible_cost :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℝ, 0≤q →
      q ≤ ((dimension N:ℝ))^(1+1/990:ℝ)/100000 →
      (⌈12*q⌉₊:ℝ)*(201/((dimension N:ℝ)*(N:ℝ)^5)) +
      (N:ℝ)^4950 * Real.exp (-(N:ℝ)^100/2) + (20000/99:ℝ)/(N:ℝ)^100 < 1/12 := by
  have e : (0:ℝ)<1/100 := by norm_num
  have mass : Tendsto (fun N : ℕ => (20000/99:ℝ)/(N:ℝ)^100) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp direction).const_mul (20000/99:ℝ)
  filter_upwards [density_tendsto.eventually_lt_const e, mass.eventually_lt_const e,
    eventually_ge_atTop (100000:ℕ)] with N hd hm hN
  intro q hq budget
  rw [exponent] at budget
  let z := (dimension N:ℝ)*(N:ℝ)^5
  have hN' : (100000:ℝ)≤N := by exact_mod_cast hN
  have hz : (100000:ℝ) ≤ z := by
    have hn1 : (1:ℝ) ≤ N := by linarith
    have p := le_self_pow₀ hn1 (by decide : 4950≠0)
    have p' : (1:ℝ)≤(N:ℝ)^5 := one_le_pow₀ hn1
    dsimp [z,dimension]
    rw [Nat.cast_pow]
    exact hN'.trans (p.trans (by
      simpa using mul_le_mul_of_nonneg_left p' (pow_nonneg (Nat.cast_nonneg (α:=ℝ) N) 4950)))
  have hz0 : 0<z := by linarith
  have c : (⌈12*q⌉₊:ℝ) < 12*q+1 := Nat.ceil_lt_add_one (by linarith)
  change q≤z/100000 at budget
  have collision : (⌈12*q⌉₊:ℝ)*(201/z) < 1/30 := by
    rw [←mul_div_assoc,div_lt_iff₀ hz0]
    linarith
  change (⌈12*q⌉₊:ℝ)*(201/z) + _ + _ < _
  linarith

#print axioms geometry
#print axioms tails
#print axioms admissible_cost
end Paper01.PairSharperScale
