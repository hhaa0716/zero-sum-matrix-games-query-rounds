import GapNoiseEmpirical
import GapNoiseTree

/-! One edge records a possibly random first batch and both second-batch
action samples. Each conditional law can depend on the full preceding
history. The two action laws can depend on the first batch. -/

namespace Paper01.GapNoiseJoint
noncomputable section
open Finset

variable {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]

abbrev Record (k : ℕ) (σ α β : Type*) := σ × (Fin k → α) × (Fin k → β)

/-- Within one edge, the first record is drawn first; its value selects
the two independent laws for the fresh empirical cuts. -/
structure Law (σ α β : Type*) [Fintype σ] [Fintype α] [Fintype β] where
  first : σ → ℝ
  rows : σ → α → ℝ
  cols : σ → β → ℝ
  first_nonneg : ∀ s, 0 ≤ first s
  first_total : ∑ s, first s = 1
  row_nonneg : ∀ s a, 0 ≤ rows s a
  row_total : ∀ s, ∑ a, rows s a = 1
  col_nonneg : ∀ s a, 0 ≤ cols s a
  col_total : ∀ s, ∑ a, cols s a = 1

def weight (L : Law σ α β) {k : ℕ} (r : Record k σ α β) : ℝ :=
  L.first r.1 * (∏ i, L.rows r.1 (r.2.1 i)) * (∏ i, L.cols r.1 (r.2.2 i))

/-- A different concrete structure can store the same observed atoms. -/
theorem weight_transport {γ : Type*} [Fintype γ] (L : Law σ α β) {k : ℕ}
    (e : γ ≃ Record k σ α β) (w : γ → ℝ) (hw : ∀ a, w a = weight L (e a))
    (f : Record k σ α β → ℝ) :
    ∑ a, w a * f (e a) = ∑ r, weight L r * f r := by
  simpa only [hw] using e.sum_comp (fun r => weight L r * f r)

theorem factor (L : Law σ α β) {k : ℕ} (f : σ → (Fin k → α) → ℝ)
    (g : σ → (Fin k → β) → ℝ) :
    (∑ r : Record k σ α β, weight L r * (f r.1 r.2.1 * g r.1 r.2.2)) =
      ∑ s, L.first s * ((∑ a, (∏ j, L.rows s (a j)) * f s a) *
        (∑ b, (∏ j, L.cols s (b j)) * g s b)) := by
  classical
  simp only [Fintype.sum_prod_type, weight, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem total (L : Law σ α β) (k : ℕ) :
    ∑ r : Record k σ α β, weight L r = 1 := by
  have h := factor L (fun _ (_ : Fin k → α) => (1 : ℝ)) (fun _ _ => 1)
  simpa only [mul_one, GapNoiseEmpirical.mass _ (L.row_total _) k,
    GapNoiseEmpirical.mass _ (L.col_total _) k, L.first_total] using h

def kernel (k : ℕ) (laws : List (Record k σ α β) → Law σ α β) :
    GapNoiseTree.Kernel (Record k σ α β) where
  w h r := weight (laws h) r
  nonneg h r := mul_nonneg (mul_nonneg ((laws h).first_nonneg r.1)
    (Finset.prod_nonneg fun j _ => (laws h).row_nonneg r.1 (r.2.1 j)))
    (Finset.prod_nonneg fun j _ => (laws h).col_nonneg r.1 (r.2.2 j))
  total h := total (laws h) k

def error {γ : Type*} [Fintype γ] {k : ℕ} (w v : γ → ℝ) (a : Fin k → γ) : ℝ :=
  (∑ i, v (a i)) / k - ∑ j, w j * v j

theorem row_mgf (L : Law σ α β) {k : ℕ} (hk : 0 < k) (v : σ → α → ℝ)
    (hv : ∀ s a, v s a ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    (∑ r : Record k σ α β, weight L r *
      Real.exp (u * error (L.rows r.1) (v r.1) r.2.1)) ≤ Real.exp (u^2 / (8*k)) := by
  have h := factor L (fun s (a : Fin k → α) => Real.exp (u * error (L.rows s) (v s) a))
    (fun _ _ => 1)
  simp only [mul_one, GapNoiseEmpirical.mass _ (L.col_total _) k] at h
  rw [h]
  calc
    _ ≤ ∑ s, L.first s * Real.exp (u^2 / (8*k)) := Finset.sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (GapNoiseEmpirical.iid _ _ (L.row_nonneg s) (L.row_total s)
        (hv s) k hk u) (L.first_nonneg s))
    _ = _ := by rw [← Finset.sum_mul, L.first_total, one_mul]

theorem col_mgf (L : Law σ α β) {k : ℕ} (hk : 0 < k) (v : σ → β → ℝ)
    (hv : ∀ s a, v s a ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    (∑ r : Record k σ α β, weight L r *
      Real.exp (u * error (L.cols r.1) (v r.1) r.2.2)) ≤ Real.exp (u^2 / (8*k)) := by
  have h := factor L (fun _ (_ : Fin k → α) => 1)
    (fun s a => Real.exp (u * error (L.cols s) (v s) a))
  simp only [one_mul, mul_one, GapNoiseEmpirical.mass _ (L.row_total _) k] at h
  rw [h]
  calc
    _ ≤ ∑ s, L.first s * Real.exp (u^2 / (8*k)) := Finset.sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (GapNoiseEmpirical.iid _ _ (L.col_nonneg s) (L.col_total s)
        (hv s) k hk u) (L.first_nonneg s))
    _ = _ := by rw [← Finset.sum_mul, L.first_total, one_mul]

/-- Either direction holds on the common edge law, including first-batch
randomness and the other player's fresh observations. -/
theorem row_signed (L : Law σ α β) {k : ℕ} (hk : 0 < k) (v : σ → α → ℝ)
    (hv : ∀ s a, v s a ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    let err (r : Record k σ α β) := error (L.rows r.1) (v r.1) r.2.1
    (∑ r, weight L r * Real.exp (u * err r) ≤ Real.exp (u^2 / (8*k))) ∧
    (∑ r, weight L r * Real.exp (-(u * err r)) ≤ Real.exp (u^2 / (8*k))) := by
  dsimp only
  exact ⟨row_mgf L hk v hv u, by simpa only [neg_mul, neg_sq] using (row_mgf L hk v hv (-u))⟩

theorem col_signed (L : Law σ α β) {k : ℕ} (hk : 0 < k) (v : σ → β → ℝ)
    (hv : ∀ s a, v s a ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    let err (r : Record k σ α β) := error (L.cols r.1) (v r.1) r.2.2
    (∑ r, weight L r * Real.exp (u * err r) ≤ Real.exp (u^2 / (8*k))) ∧
    (∑ r, weight L r * Real.exp (-(u * err r)) ≤ Real.exp (u^2 / (8*k))) := by
  dsimp only
  exact ⟨col_mgf L hk v hv u, by simpa only [neg_mul, neg_sq] using (col_mgf L hk v hv (-u))⟩

#print axioms row_signed
#print axioms col_signed

end
end Paper01.GapNoiseJoint
