import WholeModel
import FrontBitBlocks
import ZeroError
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! One-sided entry rounding changes the value and the gap of every fixed
strategy pair by at most one grid step. -/
namespace Paper01.CurveRoundTransfer
open Upper.IntervalSolver Upper.ZeroError ValueQueryModel Finset
noncomputable section

def count (d : ℕ) (a : ℚ) : ℕ := ⌊(d : ℚ) * a⌋₊

theorem count_le (d : ℕ) {a : ℚ} (ha : a ≤ 1) : count d a ≤ d :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d : 0 ≤ (d:ℚ)))

def rounded {n : ℕ} (d : ℕ) (A : MatrixInput n) (i j : Fin n) : ℝ :=
  (count d (A i j) : ℝ) / d

theorem entry {n d : ℕ} (hd : 0 < d) (A : MatrixInput n)
    (hA : BinaryReduction.WholeWindow.Allowed .rational A) (i j : Fin n) :
    rounded d A i j ≤ (A i j : ℝ) ∧ (A i j : ℝ) ≤ rounded d A i j + 1/d := by
  have de : (0:ℝ) < d := by exact_mod_cast hd
  have lo : (count d (A i j) : ℚ) ≤ d * A i j :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg d) (hA i j).1)
  have hi : (d:ℚ) * A i j ≤ count d (A i j) + 1 := (Nat.lt_floor_add_one _).le
  have l : (count d (A i j) : ℝ) ≤ (d:ℝ) * (A i j : ℝ) := by exact_mod_cast lo
  have h : (d:ℝ) * (A i j : ℝ) ≤ (count d (A i j) : ℝ) + 1 := by exact_mod_cast hi
  unfold rounded
  constructor
  · exact (div_le_iff₀ de).2 (by linarith)
  · rw [← add_div]
    exact (le_div_iff₀ de).2 (by linarith)

private theorem mean_shift {I : Type*} [Fintype I] (x : Mix I) (f : I → ℝ) (e : ℝ) :
    mean x (fun i => f i + e) = mean x f + e := by
  simp [mean, mul_add, sum_add_distrib, ← sum_mul, x.property.2]

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem value_gap {A M : I → J → ℝ} {e : ℝ}
    (approx : ∀ i j, M i j ≤ A i j ∧ A i j ≤ M i j + e) (x : Mix I) (y : Mix J) :
    gameValue M ≤ gameValue A ∧ gameValue A ≤ gameValue M + e ∧
      fullGap A x y ≤ fullGap M x y + e := by
  have upper_shift (q : Mix J) (i : I) : mean q (A i) ≤ mean q (M i) + e := by
    rw [← mean_shift]
    exact mean_mono q (fun j => (approx i j).2)
  have lower_mono (p : Mix I) (j : J) :
      mean p (fun i => M i j) ≤ mean p (fun i => A i j) :=
    mean_mono p (fun i => (approx i j).1)
  obtain ⟨u,v,saddle⟩ := exact_pair M
  have c := certificate_sound M u v
  change lower M u (lo M u) ∧ upper M v (hi M v) at c
  change hi M v - lo M u ≤ 0 at saddle
  obtain ⟨hl,hu⟩ := bounds_value c.1 c.2
  have physical := bounds_value (A:=A) (x:=u) (y:=v)
    (show lower A u (lo M u) from fun j => (c.1 j).trans (lower_mono u j))
    (show upper A v (hi M v + e) from fun i => (upper_shift v i).trans (by linarith [c.2 i]))
  have high : hi A y ≤ hi M y + e := sup'_le _ _ (fun i _ =>
    (upper_shift y i).trans (add_le_add (le_sup' (fun r => mean y (M r)) (mem_univ i)) le_rfl))
  have low : lo M x ≤ lo A x := le_inf' _ _ (fun j _ =>
    (inf'_le (fun c => mean x (fun i => M i c)) (mem_univ j)).trans (lower_mono x j))
  change _ ∧ _ ∧ hi A y - lo A x ≤ hi M y - lo M x + e
  exact ⟨by linarith [physical.1], by linarith [physical.2], by linarith⟩

theorem transfer_err {n d : ℕ} [NeZero n] (hd : 0 < d) (A : MatrixInput n)
    (hA : BinaryReduction.WholeWindow.Allowed .rational A) (x y : Mix (Fin n))
    (v τ : ℝ) (hv : |v - gameValue (rounded d A)| ≤ τ/2)
    (hg : fullGap (rounded d A) x y ≤ τ) :
    |v - gameValue (fun i j => (A i j : ℝ))| ≤ τ/2 + 1/d ∧
      fullGap (fun i j => (A i j : ℝ)) x y ≤ τ + 1/d := by
  obtain ⟨lo',hi',gap⟩ := value_gap (entry hd A hA) x y
  have h := abs_le.mp hv
  have nonneg : 0 ≤ (1:ℝ)/d := by positivity
  exact ⟨abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩,by linarith⟩

open BinaryReduction.WholeWindow

def roundedRat {n : ℕ} (d : ℕ) (A : MatrixInput n) : MatrixInput n :=
  fun i j => (FrontBitBlocks.ones d (A i j) : ℚ) / d

theorem good {n d : ℕ} [NeZero n] (hd : 0 < d) (A : MatrixInput n)
    (hA : Allowed .rational A) (τ s : ℝ) (o : Output .both n)
    (ok : Good (roundedRat d A) τ .both o)
    (hv : τ/2 + 1/d ≤ s/2) (hg : τ + 2/d ≤ s) : Good A s .both o := by
  obtain ⟨v,x,y⟩ := o
  have eqm : (fun i j => (roundedRat d A i j : ℝ)) = rounded d A := by
    funext i j
    simp [roundedRat, rounded, count, FrontBitBlocks.ones]
  change |v - gameValue (fun i j => (roundedRat d A i j : ℝ))| ≤ τ/2 ∧
    fullGap (fun i j => (roundedRat d A i j : ℝ))
      (Upper.OutputMatch.upperModelStrategy x) (Upper.OutputMatch.upperModelStrategy y) ≤ τ at ok
  rw [eqm] at ok
  have h := transfer_err hd A hA _ _ v τ ok.1 ok.2
  have step : (1:ℝ)/d ≤ 2/d := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨h.1.trans hv,h.2.trans ((add_le_add_right step τ).trans hg)⟩

#print axioms count_le
#print axioms entry
#print axioms value_gap
#print axioms transfer_err
#print axioms good
end
end Paper01.CurveRoundTransfer
