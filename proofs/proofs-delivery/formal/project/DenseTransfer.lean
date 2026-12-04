import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 3: the deterministic transfer from one restricted minimax solve to
the next feasible point. The column covering event is uniform over all
dominated vectors. In particular, the choice of the next point may depend on
the sampled columns. -/

namespace Paper01.Upper.DenseTransfer

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

def Simplex (x : J → ℝ) : Prop := (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1

def dot {S : Type*} [Fintype S] (x f : S → ℝ) : ℝ := ∑ i, x i * f i

theorem dot_add_weights {S : Type*} [Fintype S] (x y f : S → ℝ) :
    dot (fun i => x i + y i) f = dot x f + dot y f := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_const {S : Type*} [Fintype S] {x : S → ℝ} (hx : Simplex x)
    (f : S → ℝ) (c : ℝ) : dot x (fun i => f i + c) = dot x f + c := by
  simp [dot, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx.2]

theorem dot_mono {S : Type*} [Fintype S] {x f g : S → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hfg : ∀ i, f i ≤ g i) : dot x f ≤ dot x g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hx i)

theorem dot_swap (x : I → ℝ) (y : J → ℝ) (M : I → J → ℝ) :
    dot y (fun j => dot x (fun i => M i j)) = dot x (fun i => dot y (M i)) := by
  unfold dot
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def filled (A : I → J → ℝ) (B : Set I) (sample : Set J) (i : I) (j : J) : ℝ :=
  open Classical in if i ∈ B ∨ j ∈ sample then A i j else 1

/-- Exact event provided by the column sampling lemma, with cap equal to D r. -/
def ColumnCover (A : I → J → ℝ) (sample : Set J) (cap : J → ℝ) (δ : ℝ) : Prop :=
  ∀ u : J → ℝ, (∀ j, 0 ≤ u j ∧ u j ≤ cap j) → (∑ j, u j) ≤ 1 →
    ∃ u' : J → ℝ, (∀ j, 0 ≤ u' j) ∧ (∀ j, j ∉ sample → u' j = 0) ∧
      (∑ j, u' j) = ∑ j, u j ∧ ∀ i, |dot u' (A i) - dot u (A i)| ≤ δ

omit [Fintype I] in
/-- Entrywise filling by one preserves the primal upper bound on every row. -/
theorem true_primal_le {A : I → J → ℝ} (B : Set I) (sample : Set J)
    (hA : ∀ i j, A i j ≤ 1) {y : J → ℝ} (hy : Simplex y) {w : ℝ}
    (primal : ∀ i, dot y (filled A B sample i) ≤ w) (i : I) : dot y (A i) ≤ w := by
  apply le_trans (dot_mono hy.1 ?_) (primal i)
  intro j
  unfold filled
  split <;> simp_all

/-- Starting from a dual LP certificate, the two sampling guarantees, and a
point feasible on the enlarged set of observed rows, derive w ≤ v+2δ+h.
The right-hand tail is the actual sum of the clipped coordinates of q. -/
theorem transfer {A : I → J → ℝ} (B B' : Set I) (sample : Set J) (hBB' : B ⊆ B')
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (cap : J → ℝ) (hcap : ∀ j, 0 ≤ cap j)
    {v δ w : ℝ} (cover : ColumnCover A sample cap δ)
    {q : J → ℝ} (hq : Simplex q) (hqFeasible : ∀ i ∈ B', dot q (A i) ≤ v)
    {x xhat : I → ℝ} (hxhat : Simplex xhat) (hsupport : ∀ i, i ∉ B' → xhat i = 0)
    (dual : ∀ z : J → ℝ, Simplex z → (∀ i ∈ B, dot z (A i) ≤ v+δ) →
      w ≤ dot z (fun j => dot x (fun i => filled A B sample i j)))
    (approx : ∀ j, |dot x (fun i => filled A B sample i j) -
        dot xhat (fun i => filled A B sample i j)| ≤ δ) :
    w ≤ v + 2*δ + ∑ j, max (q j - cap j) 0 := by
  classical
  let u := fun j => min (q j) (cap j)
  let tail := fun j => max (q j - cap j) 0
  have hsplit (j : J) : u j + tail j = q j := by
    dsimp [u, tail]
    rcases le_total (q j) (cap j) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  have hu (j : J) : 0 ≤ u j ∧ u j ≤ cap j :=
    ⟨le_min (hq.1 j) (hcap j), min_le_right _ _⟩
  have hle : (∑ j, u j) ≤ 1 := by
    rw [← hq.2]
    exact Finset.sum_le_sum (fun j _ => min_le_left _ _)
  obtain ⟨u', hpos, hsupp, hmass, herr⟩ := cover u hu hle
  let z := fun j => u' j + tail j
  have htail (j : J) : 0 ≤ tail j := le_max_right _ _
  have hz : Simplex z := by
    refine ⟨fun j => add_nonneg (hpos j) (htail j), ?_⟩
    change ∑ j, (u' j + tail j) = 1
    rw [Finset.sum_add_distrib, hmass, ← Finset.sum_add_distrib]
    simpa only [hsplit] using hq.2
  have hqsplit (f : J → ℝ) : dot u f + dot tail f = dot q f := by
    rw [← dot_add_weights]
    simp only [hsplit]
  have hrow (i : I) : dot z (A i) ≤ dot q (A i) + δ := by
    change dot (fun j => u' j + tail j) (A i) ≤ _
    rw [dot_add_weights, ← hqsplit (A i)]
    have := (abs_le.mp (herr i)).2
    linarith
  have sampled (i : I) : dot u' (filled A B sample i) = dot u' (A i) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ sample
    · simp [filled, hj]
    · simp [hsupp j hj]
  have residual (i : I) : dot tail (filled A B sample i) ≤ dot tail (A i) + ∑ j, tail j := by
    unfold dot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hh : filled A B sample i j ≤ A i j + 1 := by
      unfold filled
      split <;> linarith [(hA i j).1]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hh (htail j)
  have synth (i : I) : dot z (filled A B sample i) ≤ dot q (A i) + (δ + ∑ j, tail j) := by
    change dot (fun j => u' j + tail j) (filled A B sample i) ≤ _
    rw [dot_add_weights, sampled i, ← hqsplit (A i)]
    linarith [(abs_le.mp (herr i)).2, residual i]
  have feasible : ∀ i ∈ B, dot z (A i) ≤ v+δ :=
    fun i hi => (hrow i).trans (add_le_add_left (hqFeasible i (hBB' hi)) δ)
  have emp : dot xhat (fun i => dot q (A i)) ≤ v := by
    calc
      _ ≤ ∑ i, xhat i * v := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ B'
        · exact mul_le_mul_of_nonneg_left (hqFeasible i hi) (hxhat.1 i)
        · simp [hsupport i hi]
      _ = v := by rw [← Finset.sum_mul, hxhat.2, one_mul]
  have sampledDual (j : J) :
      dot x (fun i => filled A B sample i j) ≤ dot xhat (fun i => filled A B sample i j) + δ := by
    linarith [(abs_le.mp (approx j)).2]
  calc
    w ≤ _ := dual z hz feasible
    _ ≤ _ := dot_mono hz.1 sampledDual
    _ = dot xhat (fun i => dot z (filled A B sample i)) + δ := by
      rw [dot_add_const hz, dot_swap]
    _ ≤ _ := add_le_add_left (dot_mono hxhat.1 synth) δ
    _ = dot xhat (fun i => dot q (A i)) + (δ + ∑ j, tail j) + δ := by
      rw [dot_add_const hxhat]
    _ ≤ v + 2*δ + ∑ j, max (q j - cap j) 0 := by change _ ≤ v + 2*δ + ∑ j, tail j; linarith

#print axioms transfer
#print axioms true_primal_le

end Paper01.Upper.DenseTransfer
