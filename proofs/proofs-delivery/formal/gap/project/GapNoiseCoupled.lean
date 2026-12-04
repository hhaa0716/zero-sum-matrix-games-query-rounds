import GapNoiseJoint
import GapNoiseMain

/-! Joint posterior-noise bound for the row and column cuts on the same
sequence of two-batch records from one fixed payoff table. -/

namespace Paper01.GapNoiseCoupled
noncomputable section
open Finset GapNoise GapNoiseTree GapNoiseJoint

variable {ι κ σ α β : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [Fintype α] [Fintype β]

/-- Predictable priors, possibly observation-dependent posteriors, and a
KL budget which holds on every terminal history. -/
structure Centers (κ ι : Type*) [Fintype ι] (T : ℕ) (K : ℝ) where
  p : List κ → ι → ℝ
  q : List κ → κ → ι → ℝ
  prior_nonneg : ∀ h i, 0 ≤ p h i
  prior_sum : ∀ h, ∑ i, p h i = 1
  post_nonneg : ∀ h a i, 0 ≤ q h a i
  post_sum : ∀ h a, ∑ i, q h a i = 1
  support : ∀ h a i, 0 < q h a i → 0 < p h i
  budget : ∀ h : List κ, h.length = T →
    acc (fun r a => divergence (q r a) (p r)) h ≤ K

def rowError {k : ℕ} (A : α → β → ℝ)
    (laws : List (Record k σ α β) → Law σ α β)
    (h : List (Record k σ α β)) (a : Record k σ α β) (i : α) : ℝ :=
  error ((laws h).cols a.1) (A i) a.2.2

def colError {k : ℕ} (A : α → β → ℝ)
    (laws : List (Record k σ α β) → Law σ α β)
    (h : List (Record k σ α β)) (a : Record k σ α β) (j : β) : ℝ :=
  error ((laws h).rows a.1) (fun i => A i j) a.2.1

def Bad {T : ℕ} {K : ℝ} (c : Centers κ ι T K) (e : List κ → κ → ι → ℝ)
    (lam v δ : ℝ) (h : List κ) : Prop :=
  K + (T : ℝ)*(v + Real.log 2) + Real.log (1/δ) ≤
    lam * acc (fun r a => |score (c.q r a) (e r a)|) h

noncomputable instance {T : ℕ} {K : ℝ} (c : Centers κ ι T K)
    (e : List κ → κ → ι → ℝ) (lam v δ : ℝ) :
    DecidablePred (Bad c e lam v δ) := fun _ => Classical.propDecidable _

theorem mean_add (P : Kernel κ) (F G : List κ → ℝ) (T : ℕ) (h : List κ) :
    mean P (fun p => F p + G p) T h = mean P F T h + mean P G T h := by
  induction T generalizing h with
  | zero => rfl
  | succ t ih => simp only [mean, ih, mul_add, Finset.sum_add_distrib]

theorem union_mass (P : Kernel κ) (R C : List κ → Prop)
    [DecidablePred R] [DecidablePred C] (T : ℕ) (δR δC : ℝ)
    (hR : mean P (fun h => if R h then 1 else 0) T [] ≤ δR)
    (hC : mean P (fun h => if C h then 1 else 0) T [] ≤ δC) :
    mean P (fun h => if R h ∨ C h then 1 else 0) T [] ≤ δR + δC := by
  calc
    _ ≤ mean P (fun h => (if R h then 1 else 0) + (if C h then 1 else 0)) T [] := by
      apply mean_mono_length
      intro h _
      by_cases hr : R h <;> by_cases hc : C h <;> simp [hr,hc]
    _ ≤ _ := (mean_add P _ _ T []).le.trans (add_le_add hR hC)

/-- Use the corresponding simultaneous good event when combining this
bound with the other success events of the query algorithm. -/
theorem good_mass (P : Kernel κ) (R C : List κ → Prop)
    [DecidablePred R] [DecidablePred C] (T : ℕ) (δ : ℝ)
    (bad : mean P (fun h => if R h ∨ C h then 1 else 0) T [] ≤ δ) :
    1 - δ ≤ mean P (fun h => if ¬R h ∧ ¬C h then 1 else 0) T [] := by
  have hi (h : List κ) : (if R h ∨ C h then (1 : ℝ) else 0) +
      (if ¬R h ∧ ¬C h then 1 else 0) = 1 := by
    by_cases hr : R h <;> by_cases hc : C h <;> simp [hr,hc]
  have eq := mean_add P (fun h => if R h ∨ C h then 1 else 0)
    (fun h => if ¬R h ∧ ¬C h then 1 else 0) T []
  simp only [hi, mean_one] at eq
  linarith

/-- The joint event is evaluated on the same first-batch draw, pair of
empirical samples, and history. The two bad events need not be independent. -/
theorem coupled {k T : ℕ} (hk : 0 < k) (A : α → β → ℝ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (laws : List (Record k σ α β) → Law σ α β)
    {KR KC : ℝ} (row : Centers (Record k σ α β) α T KR)
    (col : Centers (Record k σ α β) β T KC)
    (lam δR δC : ℝ) (hR : 0 < δR) (hC : 0 < δC) :
    mean (kernel k laws) (fun h =>
      if Bad row (rowError A laws) lam (lam^2/(8*k)) δR h ∨
          Bad col (colError A laws) lam (lam^2/(8*k)) δC h then 1 else 0) T [] ≤ δR+δC := by
  apply union_mass
  · exact GapNoiseMain.path_bound _ row.p row.q _ lam _ KR δR T hR row.prior_nonneg
      row.prior_sum row.post_nonneg row.post_sum row.support
      (fun h i => (col_signed (laws h) hk (fun _ j => A i j) (fun _ => hA i) lam).1)
      (fun h i => (col_signed (laws h) hk (fun _ j => A i j) (fun _ => hA i) lam).2)
      row.budget
  · exact GapNoiseMain.path_bound _ col.p col.q _ lam _ KC δC T hC col.prior_nonneg
      col.prior_sum col.post_nonneg col.post_sum col.support
      (fun h j => (row_signed (laws h) hk (fun _ i => A i j) (fun _ i => hA i j) lam).1)
      (fun h j => (row_signed (laws h) hk (fun _ i => A i j) (fun _ i => hA i j) lam).2)
      col.budget

/-- Directly bound the sum of the two cumulative errors used in the
two local-saddle inequalities. -/
theorem coupled_sum {k T : ℕ} (hk : 0 < k) (A : α → β → ℝ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (laws : List (Record k σ α β) → Law σ α β)
    {KR KC : ℝ} (row : Centers (Record k σ α β) α T KR)
    (col : Centers (Record k σ α β) β T KC)
    (lam δR δC : ℝ) (hR : 0 < δR) (hC : 0 < δC) :
    let v := lam^2/(8*k)
    mean (kernel k laws) (fun h =>
      if KR + KC + 2*(T : ℝ)*(v + Real.log 2) + Real.log (1/δR) + Real.log (1/δC) ≤
          lam * (acc (fun r a => |score (row.q r a) (rowError A laws r a)|) h +
            acc (fun r a => |score (col.q r a) (colError A laws r a)|) h) then 1 else 0)
      T [] ≤ δR + δC := by
  dsimp only
  refine (mean_mono_length (kernel k laws) _ _ T [] ?_).trans
    (coupled hk A hA laws row col lam δR δC hR hC)
  intro h _
  split
  next big =>
    have hu : Bad row (rowError A laws) lam (lam^2/(8*k)) δR h ∨
        Bad col (colError A laws) lam (lam^2/(8*k)) δC h := by
      by_cases hr : Bad row (rowError A laws) lam (lam^2/(8*k)) δR h
      · exact Or.inl hr
      apply Or.inr
      by_contra hc
      unfold Bad at hr hc
      have sr := lt_of_not_ge hr
      have sc := lt_of_not_ge hc
      nlinarith
    simp [hu]
  next => split <;> norm_num

#print axioms coupled
#print axioms coupled_sum
end
end Paper01.GapNoiseCoupled
