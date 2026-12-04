import CrossBudget
import CrossCompress
import CrossTrimmed

/-! Uniform parameter choices for the estimator using the two trimmed phase
averages. Both branches use the same deterministic cap on paid matrix entries. -/
namespace BinaryReduction.CrossParameters

noncomputable section

def N (s : ℝ) : ℕ := ⌈1/s⌉₊ + 1
def T (s : ℝ) : ℕ := N s + 1
def delta (s : ℝ) : ℝ := s^2 / (2*(1+s))
def k (n : ℕ) (s : ℝ) : ℕ := CrossCompress.supportSize n (delta s)
def L (n : ℕ) (s : ℝ) : ℕ :=
  1 + ⌈Real.log ((n ^ k n s * (n+1) : ℕ) : ℝ) - Real.log (1/6 : ℝ)⌉₊
def m (n : ℕ) (s : ℝ) : ℕ := CrossBudget.seedSize n (T s) (L n s)
def b (n : ℕ) (s : ℝ) : ℕ := CrossBudget.addSize n (T s) (L n s)
def Q (n : ℕ) (s : ℝ) : ℕ := min (n^2) (n*(T s)*(16*L n s + 2*k n s))
def rounds (s : ℝ) : ℕ := 2*N s+1

theorem N_pos (s : ℝ) : 0 < N s := Nat.succ_pos _
theorem T_pos (s : ℝ) : 0 < T s := Nat.succ_pos _
theorem delta_pos {s : ℝ} (hs : 0<s) : 0 < delta s := by unfold delta; positivity
theorem k_pos {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0<s) : 0 < k n s :=
  CrossCompress.supportSize_pos hn (delta_pos hs)
theorem L_pos (n : ℕ) (s : ℝ) : 0 < L n s := by unfold L; omega
theorem m_pos {n : ℕ} (hn : 0<n) (s : ℝ) : 0 < m n s := by
  have h : 0 < CrossBudget.scale n (T s) (L n s) := by
    unfold CrossBudget.scale
    exact Real.sqrt_pos.2 (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (T_pos s) hn) (L_pos n s))
  exact Nat.ceil_pos.mpr h

theorem hit_budget {n : ℕ} (hn : 0<n) (s : ℝ) :
    Real.log ((n ^ k n s * (n+1) : ℕ) : ℝ) - Real.log (1/6 : ℝ)
      ≤ (m n s : ℝ) * ((b n s : ℝ)/n) := by
  apply le_trans _ (CrossBudget.coverage_product hn (T_pos s) (L_pos n s))
  have hc := Nat.le_ceil (Real.log ((n ^ k n s * (n+1) : ℕ) : ℝ) - Real.log (1/6 : ℝ))
  unfold L
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

theorem rounds_eq (s : ℝ) : rounds s = 2*⌈1/s⌉₊ + 3 := by unfold rounds N; omega

theorem target_width {s : ℝ} (hs : 0<s) :
    1/(N s : ℝ) + 2*delta s ≤ s := CrossTrimmed.target_width hs

theorem small_cost {n : ℕ} (hn : 0<n) (s : ℝ) (small : T s * L n s < n) :
    min (n^2) ((m n s + T s*b n s)^2 + 2*n*k n s*T s) ≤ Q n s :=
  min_le_min_left _ (CrossBudget.total_below_threshold _ hn (T_pos s) (L_pos n s) small)

theorem full_cost {n : ℕ} (s : ℝ) (full : n ≤ T s * L n s) : n^2 ≤ Q n s := by
  refine le_min le_rfl ?_
  have ht := CrossBudget.full_threshold full
  calc
    n^2 ≤ T s*n*L n s := ht
    _ = n*T s*L n s := by ring
    _ ≤ n*T s*(16*L n s+2*k n s) := Nat.mul_le_mul_left _ (by omega)

#print axioms hit_budget
#print axioms small_cost
#print axioms full_cost
end
end BinaryReduction.CrossParameters
