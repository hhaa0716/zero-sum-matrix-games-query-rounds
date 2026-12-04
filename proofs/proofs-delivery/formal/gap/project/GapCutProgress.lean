import GapCutFit

/-! Interface from the individual shell covers for a local saddle to both
representations at once, with truncation multipliers exp(u_i). -/
namespace Paper01.GapCutProgress
open Finset FrontCover Upper.DenseTransfer GapCutFit GapCutLocal GapCut
noncomputable section
variable {K I J : Type*} [Fintype I] [Fintype J] {H : ℕ}

def caps (u : ℕ → ℝ) (p : K → ℝ) : ℕ → K → ℝ
  | 0 => fun _ => 0
  | k+1 => fun j => Real.exp (u k) * p j

def limits (u : ℕ → ℝ) (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => B / u k

theorem caps_monotone (u : ℕ → ℝ) (mu : Monotone u) (p : K → ℝ) (hp : ∀ j, 0 ≤ p j)
    (j : K) : Monotone (fun i => caps u p i j) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact mul_nonneg (Real.exp_pos _).le (hp _)
  | succ i =>
    change Real.exp (u i) * p j ≤ Real.exp (u (i+1)) * p j
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mu (Nat.le_succ i))) (hp j)

theorem represents {A : I → J → ℝ} {bs bl : ℝ} (S : Stage A bs bl)
    (u : ℕ → ℝ) (B : ℝ) (mu : Monotone u)
    (p nx : I → ℝ) (q ny : J → ℝ) (hp : Simplex p) (hx : Simplex nx)
    (hq : Simplex q) (hy : Simplex ny)
    (pr : ℕ → Set I) (pc : ℕ → Set J) (mr : Monotone pr) (mc : Monotone pc)
    (rowSet : S.rows = poly (levels (H:=H) pr) (levels (limits u B)))
    (colSet : S.cols = poly (levels (H:=H) pc) (levels (limits u B))) (δ : ℕ → ℝ)
    (rc : ∀ i < H+1, ColumnCover (fun (_ : Unit) r => dot S.y (A r))
      (pr (i+1)) (caps u p (i+1)) (δ i))
    (cc : ∀ i < H+1, ColumnCover (fun (_ : Unit) j => dot S.x (fun r => A r j))
      (pc (i+1)) (caps u q (i+1)) (δ i))
    (rt : ∀ i : Fin (H+1), tailMass nx (caps u p (i.val+1)) ≤ B / u i.val)
    (ct : ∀ i : Fin (H+1), tailMass ny (caps u q (i.val+1)) ≤ B / u i.val) :
    Represents S nx ny (∑ i ∈ range (H+1), δ i) := by
  apply stage_represents S
  · rw [rowSet]
    exact fits _ _ hx _ _ _ _ (fun _ => rfl) (caps_monotone u mu p hp.1) mr rc rt
  · rw [colSet]
    exact fits _ _ hy _ _ _ _ (fun _ => rfl) (caps_monotone u mu q hq.1) mc cc ct

#print axioms represents
end
end Paper01.GapCutProgress
