import Mathlib.Tactic

/-! A cofinal integer scale for the two-set terminal lower bound at s=1/100.
Every size is an exact power. Ordinary layers, the two masked terminal
collisions, and the final pair collision are all paid by 1/(n N²). -/
namespace Paper01.PairScale

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

def n (N : ℕ) := N^4950
def d (N : ℕ) := N^297
def m (N : ℕ) := N^1287
def g (N : ℕ) := N^792
def u (N : ℕ) := N^1683
def topWidth (N : ℕ) := N^4752
def t (N a : ℕ) : ℕ := if a < 99 then N^(4950-2*(a+1)) else u N

theorem parameters {N : ℕ} (h : 2 ≤ N) :
    0 < d N ∧ 0 < g N ∧ g N ≤ m N ∧ m N ≤ n N ∧ 0 < u N ∧
      u N < topWidth N ∧ topWidth N < n N ∧ 198 ≤ n N := by
  have hb : 1 ≤ N := by omega
  have fit : 198 ≤ N^8 := by
    calc
      198 ≤ (2:ℕ)^8 := by decide
      _ ≤ _ := Nat.pow_le_pow_left h 8
  exact ⟨Nat.pow_pos (by omega), Nat.pow_pos (by omega),
    pow_le_pow_right' hb (by decide : 792 ≤ 1287),
    pow_le_pow_right' hb (by decide : 1287 ≤ 4950), Nat.pow_pos (by omega),
    Nat.pow_lt_pow_right h (by decide : 1683 < 4752),
    Nat.pow_lt_pow_right h (by decide : 4752 < 4950),
    fit.trans (pow_le_pow_right' hb (by decide : 8 ≤ 4950))⟩

@[simp] theorem last_width (N : ℕ) : t N 98 = topWidth N := rfl
@[simp] theorem last_terminal (N : ℕ) : t N 99 = u N := rfl

theorem first_mul (N : ℕ) : t N 0 * N^2 = n N := by
  change N^4948 * N^2 = N^4950
  rw [← pow_add]

theorem step_mul {N : ℕ} (h : 1 ≤ N) (a : ℕ) (ha : a<99) :
    t N (a+1) * N^2 ≤ t N a := by
  unfold t
  rw [if_pos ha]
  split_ifs with hnext
  · rw [← pow_add]
    exact pow_le_pow_right' h (by omega)
  · change N^1683 * N^2 ≤ N^_
    rw [← pow_add]
    exact pow_le_pow_right' h (by omega)

theorem bounds {N : ℕ} (h : 2 ≤ N) (a : ℕ) (ha : a<99) :
    topWidth N ≤ t N a ∧ t N a ≤ n N ∧ 0 < t N a ∧ t N (a+1) < t N a := by
  have hb : 1 ≤ N := by omega
  have hn : 0 < t N (a+1) := by unfold t u; split <;> exact Nat.pow_pos (by omega)
  have h2 := step_mul hb a ha
  have gt : 1 < N^2 := by
    exact (show 1<(2:ℕ)^2 by decide).trans_le (Nat.pow_le_pow_left h 2)
  have lt : t N (a+1) < t N a :=
    (by simpa using Nat.mul_lt_mul_of_pos_left gt hn : t N (a+1) < t N (a+1) * N^2).trans_le h2
  refine ⟨?_,?_,hn.trans lt,lt⟩ <;> unfold t <;> rw [if_pos ha]
  · exact pow_le_pow_right' hb (by omega : 4752 ≤ 4950-2*(a+1))
  · exact pow_le_pow_right' hb (by omega : 4950-2*(a+1) ≤ 4950)

noncomputable def atom (N : ℕ) : ℝ := 1 / ((n N : ℝ)*(N:ℝ)^2)
noncomputable def envelope (N : ℕ) : ℝ := 201 * atom N

private theorem ordinary {N w v : ℕ} (hN : 2 ≤ N) (hw : 0<w) (hstep : v*N^2 ≤ w) :
    (99:ℝ)/((n N-99:ℕ):ℝ) * (v:ℝ) / (w:ℝ) ≤ 198 * atom N := by
  obtain ⟨_,_,_,_,_,_,_, hfit⟩ := parameters hN
  have hn : (0:ℝ)<n N := by exact_mod_cast (by omega : 0<n N)
  have hn198 : (198:ℝ) ≤ n N := by exact_mod_cast hfit
  have hN' : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hv : (v:ℝ)*(N:ℝ)^2 ≤ w := by exact_mod_cast hstep
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have h99 : 0 < (n N:ℝ)-99 := by linarith
  rw [Nat.cast_sub (by omega : 99≤n N), Nat.cast_ofNat, atom]
  have bounded : (99:ℝ)/((n N:ℝ)-99) ≤ 198/(n N:ℝ) := by
    apply (div_le_div_iff₀ h99 hn).mpr
    linarith
  have shrink : (v:ℝ)/w ≤ 1/(N:ℝ)^2 := by
    apply (div_le_div_iff₀ hw' (by positivity)).mpr
    simpa using hv
  calc
    _ = ((99:ℝ)/((n N:ℝ)-99))*((v:ℝ)/w) := by ring
    _ ≤ (198/(n N:ℝ))*(1/(N:ℝ)^2) := mul_le_mul bounded shrink (by positivity) (by positivity)
    _ = _ := by ring

theorem early {N : ℕ} (hN : 2 ≤ N) :
    (99:ℝ)/((n N-99:ℕ):ℝ) * (t N 0:ℝ) / (n N:ℝ) ≤ 198*atom N :=
  ordinary hN (Nat.pow_pos (by omega)) (first_mul N).le

theorem shell {N : ℕ} (hN : 2 ≤ N) {a : ℕ} (ha : a<99) :
    (99:ℝ)/((n N-99:ℕ):ℝ) * (t N (a+1):ℝ) / (t N a:ℝ) ≤ 198*atom N :=
  ordinary hN (bounds hN a ha).2.2.1 (step_mul (by omega) a ha)

private theorem invpow {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (hab : a≤b) :
    1/x^b ≤ 1/x^a := by
  have hp : 0 < x := by linarith
  exact one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_right₀ hx hab)

theorem tail_rates {N : ℕ} (hN : 2 ≤ N) :
    (m N:ℝ) * u N / ((n N:ℝ) * topWidth N) ≤ atom N ∧
    1/((d N:ℝ)*topWidth N) ≤ atom N ∧
    (g N:ℝ) / ((n N:ℝ)*u N) ≤ atom N := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1≤N)
  have hp : (0:ℝ)<N := by linarith
  simp only [atom,n,m,u,d,g,topWidth,Nat.cast_pow,←pow_add]
  constructor
  · have e : ((N:ℝ)^(1287+1683))/((N:ℝ)^(4950+4752)) = 1/(N:ℝ)^6732 := by
      rw [div_eq_div_iff (by positivity) (by positivity),←pow_add,one_mul]
    exact e.trans_le (invpow hx (by decide : 4950+2≤6732))
  constructor
  · exact invpow hx (by decide : 4950+2≤297+4752)
  · have e : ((N:ℝ)^792)/((N:ℝ)^(4950+1683)) = 1/(N:ℝ)^5841 := by
      rw [div_eq_div_iff (by positivity) (by positivity),←pow_add,one_mul]
    exact e.trans_le (invpow hx (by decide : 4950+2≤5841))

theorem density_ratio {N : ℕ} (hN : 2 ≤ N) :
    (g N : ℝ) / ((d N:ℝ)^2) = (N:ℝ)^198 := by
  have h : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  simp only [g,d,Nat.cast_pow,←pow_mul]
  rw [div_eq_iff (by positivity),←pow_add]

theorem mass_ratio {N : ℕ} (hN : 2 ≤ N) :
    ((g N:ℝ)*(d N:ℝ))/(m N:ℝ) = 1/(N:ℝ)^198 := by
  have h : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  simp only [g,d,m,Nat.cast_pow,←pow_add]
  rw [div_eq_div_iff (by positivity) (by positivity),←pow_add,one_mul]

#print axioms shell
#print axioms tail_rates
#print axioms density_ratio
#print axioms mass_ratio
end Paper01.PairScale
