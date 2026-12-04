import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! Finite accounting for the deterministic cap in the two-item upper
bound. A round either purchases at least g new labels or contracts the
remaining column count by a factor q. The same bound is valid for each
critical group even when different groups use different histories. -/
namespace Endpoint14.Amortized

def fast (counts : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => fast counts g r + if g ≤ counts r then 1 else 0

def slow (counts : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => slow counts g r + if g ≤ counts r then 0 else 1

theorem split (counts : ℕ → ℕ) (g r : ℕ) :
    fast counts g r + slow counts g r = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [fast, slow]
    split <;> omega

theorem fast_paid (counts : ℕ → ℕ) (g r : ℕ) :
    g * fast counts g r ≤ ∑ i ∈ Finset.range r, counts i := by
  induction r with
  | zero => simp [fast]
  | succ r ih =>
    simp only [fast, Finset.sum_range_succ, Nat.mul_add]
    split <;> simp_all <;> omega

theorem slow_contraction (counts left : ℕ → ℕ) (g q r : ℕ)
    (noninc : ∀ t < r, left (t+1) ≤ left t)
    (contract : ∀ t < r, counts t < g → q * left (t+1) ≤ left t) :
    q ^ slow counts g r * left r ≤ left 0 := by
  induction r with
  | zero => simp [slow]
  | succ r ih =>
    have old := ih (fun t ht => noninc t (by omega)) (fun t ht => contract t (by omega))
    rw [slow]
    by_cases e : g ≤ counts r
    · simpa [e] using (Nat.mul_le_mul_left (q ^ slow counts g r) (noninc r (by omega))).trans old
    · simpa [e, pow_succ, Nat.mul_assoc] using
        (Nat.mul_le_mul_left (q ^ slow counts g r) (contract r (by omega) (by omega))).trans old

/-- All residual columns have disappeared by the cap whenever the group
has room for at most d large purchases and s multiplicative contractions
already exceed its initial population. -/
theorem cap_clears_group (counts left : ℕ → ℕ) (g q d s r : ℕ)
    (charges : (∑ i ∈ Finset.range r, counts i) < g * (d+1))
    (many : d + s ≤ r) (factor_pos : 0 < q) (enough : left 0 < q^s)
    (noninc : ∀ t < r, left (t+1) ≤ left t)
    (contract : ∀ t < r, counts t < g → q * left (t+1) ≤ left t) :
    left r = 0 := by
  have hpaid := lt_of_le_of_lt (fast_paid counts g r) charges
  have upper : fast counts g r ≤ d := by
    by_contra! H
    exact (not_le_of_gt hpaid) (Nat.mul_le_mul_left g H)
  have num := split counts g r
  have ticks : s ≤ slow counts g r := by omega
  have powers : q^s ≤ q^(slow counts g r) := Nat.pow_le_pow_right factor_pos ticks
  have endbound := slow_contraction counts left g q r noninc contract
  by_contra! hn
  have one : 1 ≤ left r := by omega
  have huge : q^s ≤ q^(slow counts g r) * left r := powers.trans (by
    simpa using Nat.mul_le_mul_left (q ^ slow counts g r) one)
  omega

end Endpoint14.Amortized
