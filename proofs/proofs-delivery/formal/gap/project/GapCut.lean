import FrontHistory
import FrontSurvivor

/-! The deterministic cut argument for many local constraints. The representation
and probability lemmas enter only through explicitly identified hypotheses. -/
namespace Paper01.GapCut
open Finset FrontBlind FrontSurvivor FrontHistory
open Upper Upper.IntervalSolver
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A realized local game. Its feasible sets may impose arbitrarily many
additional constraints. Only the smallest and largest supports enter the
deterministic bound on the error made by filling the unread cells. -/
structure Stage (A : I → J → ℝ) (bs bl : ℝ) where
  M : I → J → ℝ
  smallR : Set I
  wideR : Set I
  smallC : Set J
  wideC : Set J
  cellRange : ∀ i j, M i j ∈ Set.Icc 0 1
  agree : ∀ i j, visible smallR smallC wideR wideC i j → A i j = M i j
  rows : Set (I → ℝ)
  cols : Set (J → ℝ)
  rowOuter : ∀ z ∈ rows, Local smallR wideR bs bl z
  colOuter : ∀ z ∈ cols, Local smallC wideC bs bl z
  x : I → ℝ
  y : J → ℝ
  w : ℝ
  hx : x ∈ rows
  hy : y ∈ cols
  rowUpper : ∀ z ∈ rows, pay M z y ≤ w
  colLower : ∀ z ∈ cols, w ≤ pay M x z

variable {A : I → J → ℝ} {bs bl : ℝ}

/-- For the exclusion argument it suffices to approximate the new centers
against this stage's local saddle strategies. The centers and these strategies
are allowed to depend on the observed entries. -/
def Represents (S : Stage A bs bl) (u : I → ℝ) (z : J → ℝ) (δ : ℝ) : Prop :=
  (∃ u' ∈ S.rows, |pay A u S.y - pay A u' S.y| ≤ δ) ∧
  (∃ z' ∈ S.cols, |pay A S.x z - pay A S.x z'| ≤ δ)

def noise (S : Stage A bs bl) (u ex : I → ℝ) (z ey : J → ℝ) : ℝ :=
  |pay A u ey - pay A u S.y| + |pay A ex z - pay A S.x z|

theorem cut_gap (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (S : Stage A bs bl)
    {u ex : I → ℝ} {z ey : J → ℝ} {δ v e : ℝ}
    (rep : Represents S u z δ) (rowCut : v + e ≤ pay A u ey)
    (colCut : pay A ex z ≤ v - e) :
    2*e ≤ 2*δ + 4*bs*bl + noise S u ex z ey := by
  obtain ⟨⟨u', hu', eu⟩, ⟨z', hz', ez⟩⟩ := rep
  have er := abs_le.mp (local_error (S.rowOuter u' hu') (S.colOuter S.y S.hy)
    hA S.cellRange S.agree)
  have ec := abs_le.mp (local_error (S.rowOuter S.x S.hx) (S.colOuter z' hz')
    hA S.cellRange S.agree)
  have nr := le_abs_self (pay A u ey - pay A u S.y)
  have nc := neg_le_abs (pay A ex z - pay A S.x z)
  unfold noise
  linarith only [rowCut, colCut, (abs_le.mp eu).2, (abs_le.mp ez).1,
    er.2, ec.1, S.rowUpper u' hu', S.colLower z' hz', nr, nc]

/-- If both cuts survive, then every unrepresentable round must cost at least
`B/2` units of potential. Every representable round must incur enough actual
two-sided empirical error to pay for its margin. This summed inequality does
not condition on a data-dependent set of good stages. -/
theorem aggregate {T : ℕ} {B v e δ : ℝ} (hB : 0 < B) (he : 0 < e)
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (err : 2*δ + 4*bs*bl ≤ e)
    (S : Fin T → Stage A bs bl) (u ex : Fin T → I → ℝ) (z ey : Fin T → J → ℝ)
    (cost : Fin T → ℝ) (hn : ∀ t, 0 ≤ cost t)
    (progress : ∀ t, Represents (S t) (u t) (z t) δ ∨ B/2 ≤ cost t)
    (rows : ∀ t, v+e ≤ pay A (u t) (ey t))
    (cols : ∀ t, pay A (ex t) (z t) ≤ v-e) :
    (T : ℝ)*e ≤ (∑ t, noise (S t) (u t) (ex t) (z t) (ey t)) +
      (2*e/B) * (∑ t, cost t) := by
  have factor : 0 ≤ 2*e/B := by positivity
  have one (t : Fin T) : e ≤ noise (S t) (u t) (ex t) (z t) (ey t) +
      (2*e/B) * cost t := by
    rcases progress t with rep | heavy
    · have hh := cut_gap hA (S t) rep (rows t) (cols t)
      linarith only [hh, err, mul_nonneg factor (hn t)]
    · have hh := mul_le_mul_of_nonneg_left heavy factor
      have eq : 2*e/B*(B/2) = e := by field_simp
      rw [eq] at hh
      have nn : 0 ≤ noise (S t) (u t) (ex t) (z t) (ey t) :=
        add_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith only [hh, nn]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_add_distrib, ←Finset.mul_sum] using
    (Finset.sum_le_sum (fun t (_ : t ∈ (univ : Finset (Fin T))) => one t))

variable {n T : ℕ}

/-- Centers chosen from nonempty prefix feasible sets really satisfy the cuts
for the original matrix, provided the full-line responses were recorded. -/
theorem recorded_cuts {A : Fin n → Fin n → ℝ} {h : Hist n} {v e : ℝ}
    (obs : Observed A h T) (u z : Fin T → Fin n → ℝ)
    (rowMem : ∀ t, u t ∈ DensePotential.feasible (Xscores h) (range (t.val+1)) (-(v+e)))
    (colMem : ∀ t, z t ∈ DensePotential.feasible h.colPay (range (t.val+1)) (v-e)) :
    (∀ t, v+e ≤ pay A (u t) (h.ys t.val).val) ∧
      (∀ t, pay A (h.xs t.val).val (z t) ≤ v-e) := by
  constructor
  · intro t
    have hcut := (rowMem t).2 t.val (mem_range.mpr (Nat.lt_succ_self t.val))
    simpa only [Xscores, neg_mul, mul_neg, sum_neg_distrib, neg_neg,
      (obs t.val t.isLt).1, mean, pay, DenseTransfer.dot, mul_comm] using neg_le_neg hcut
  · intro t
    have hcut := (colMem t).2 t.val (mem_range.mpr (Nat.lt_succ_self t.val))
    rw [pay, ←DenseTransfer.dot_swap]
    simpa only [(obs t.val t.isLt).2, mean, DenseTransfer.dot, mul_comm] using hcut

/-- Deterministic termination and sound extraction in the original history
format. The hypothesis supplies per-stage post-update centers, their actual
empirical-noise bound, and the total potential on any surviving path. -/
theorem certificate [NeZero n] {A : Fin n → Fin n → ℝ} {h : Hist n} {v e δ bs bl B : ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (obs : Observed A h T)
    (hB : 0 < B) (he : 0 < e) (err : 2*δ + 4*bs*bl ≤ e)
    (S : Fin T → Stage A bs bl) (cost : Fin T → ℝ) (hn : ∀ t, 0 ≤ cost t)
    (onSurvival : (DensePotential.feasible (Xscores h) (range T) (-(v+e))).Nonempty →
      (DensePotential.feasible h.colPay (range T) (v-e)).Nonempty →
      ∃ u z : Fin T → Fin n → ℝ,
        (∀ t, u t ∈ DensePotential.feasible (Xscores h) (range (t.val+1)) (-(v+e))) ∧
        (∀ t, z t ∈ DensePotential.feasible h.colPay (range (t.val+1)) (v-e)) ∧
        (∀ t, Represents (S t) (u t) (z t) δ ∨ B/2 ≤ cost t) ∧
        (∑ t : Fin T, noise (S t) (u t) (h.xs t.val).val (z t) (h.ys t.val).val) +
          (2*e/B) * (∑ t, cost t) < T*e) :
    FrontGrid.Good A v e (output h T v e) := by
  apply output_good obs
  intro no
  obtain ⟨sx,sy⟩ := nonempty_of_none no
  obtain ⟨u,z,rm,cm,hp,total⟩ := onSurvival sx sy
  obtain ⟨rc,cc⟩ := recorded_cuts obs u z rm cm
  exact (not_lt_of_ge (aggregate hB he hA err S u (fun t => (h.xs t.val).val) z
    (fun t => (h.ys t.val).val) cost hn hp rc cc)) total

#print axioms cut_gap
#print axioms aggregate
#print axioms recorded_cuts
#print axioms certificate
end
end Paper01.GapCut
