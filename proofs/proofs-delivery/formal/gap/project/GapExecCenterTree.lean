import GapExecCenterPath
import GapNoiseCoupled

/-! Pathwise entropy budgets directly usable on a finite tree of records.
The transition need only preserve already-observed payoff data. -/
noncomputable section
open scoped BigOperators
namespace Paper01.GapExecCenter
open Paper01.Upper Paper01.Upper.IntervalSolver
variable {n : ℕ} [NeZero n] {β : Type*}

def treeX (hist : List β → FrontHistory.Hist n) (hi : ℝ) (h : List β) :=
  xCenter (hist h) h.length hi

def treeY (hist : List β → FrontHistory.Hist n) (lo : ℝ) (h : List β) :=
  yCenter (hist h) h.length lo

def Edge (p q : Mix (Fin n)) : Prop :=
  (∀ i, p.val i = 0 → q.val i = 0) ∧
  GapNoise.divergence q.val p.val ≤ GapEntropy.entropy q.val - GapEntropy.entropy p.val

theorem tree_edges (hist : List β → FrontHistory.Hist n)
    (pref : ∀ h a, FrontHistory.Prefix h.length (hist h) (hist (a::h))) (hi lo : ℝ)
    (h : List β) (a : β) :
    Edge (treeX hist hi h) (treeX hist hi (a::h)) ∧
      Edge (treeY hist lo h) (treeY hist lo (a::h)) := by
  obtain ⟨hx,hy⟩ := prefix_centers (pref h a) hi lo
  constructor
  · simp only [treeX, List.length_cons, hx]
    exact next_estimates (FrontHistory.Xscores (hist (a::h))) h.length (-hi)
  · simp only [treeY, List.length_cons, hy]
    exact next_estimates (hist (a::h)).colPay h.length lo

omit [NeZero n] in
/-- The exact pair of hypotheses on history-indexed priors/posteriors that the
finite martingale needs, including branches where some polytope became empty. -/
theorem tree_data (p : List β → Mix (Fin n))
    (he : ∀ h a, Edge (p h) (p (a::h))) :
    (∀ h a i, 0 < (p (a::h)).val i → 0 < (p h).val i) ∧
    (∀ h, GapNoiseTree.acc (fun r a => GapNoise.divergence (p (a::r)).val (p r).val) h
       ≤ Real.log (n:ℝ)) := by
  constructor
  · intro h a i hp
    exact lt_of_le_of_ne ((p h).property.1 i)
      (fun hz => hp.ne' ((he h a).1 i hz.symm))
  · have ht (h : List β) :
        GapNoiseTree.acc (fun r a => GapNoise.divergence (p (a::r)).val (p r).val) h
        ≤ GapEntropy.entropy (p h).val - GapEntropy.entropy (p []).val := by
      induction h with
      | nil => simp [GapNoiseTree.acc]
      | cons a h ih =>
        simp only [GapNoiseTree.acc]
        linarith [(he h a).2]
    intro h
    apply (ht h).trans
    have hlo := (GapEntropyTail.entropy_bounds (p []).val (p []).property.1 (p []).property.2).1
    have hhi := (GapEntropyTail.entropy_bounds (p h).val (p h).property.1 (p h).property.2).2
    rw [Fintype.card_fin] at hlo
    change _ ≤ GapEntropy.entropy (p []).val at hlo
    change GapEntropy.entropy (p h).val ≤ _ at hhi
    linarith

omit [NeZero n] in
theorem tree_noise [Fintype β] (P : GapNoiseTree.Kernel β) (p : List β → Mix (Fin n))
    (he : ∀ h a, Edge (p h) (p (a::h))) (err : List β → β → Fin n → ℝ)
    (lam var α : ℝ) (T : ℕ) (hα : 0 < α)
    (hplus : ∀ h i, ∑ a, P.w h a * Real.exp (lam * err h a i) ≤ Real.exp var)
    (hminus : ∀ h i, ∑ a, P.w h a * Real.exp (-(lam * err h a i)) ≤ Real.exp var) :
    GapNoiseTree.mean P (fun h => if Real.log (n:ℝ) + (T:ℝ) * (var + Real.log 2) +
      Real.log (1/α) ≤ lam * GapNoiseTree.acc
        (fun r a => |GapNoise.score (p (a::r)).val (err r a)|) h then 1 else 0) T [] ≤ α := by
  have hd := tree_data p he
  exact GapNoiseMain.path_bound P (fun h => (p h).val) (fun h a => (p (a::h)).val)
    err lam var _ α T hα (fun h => (p h).property.1) (fun h => (p h).property.2)
    (fun h a => (p (a::h)).property.1) (fun h a => (p (a::h)).property.2)
    hd.1 hplus hminus (fun h _ => hd.2 h)

/-- Package the real priors and posteriors for the joint row-column noise law. -/
def noiseCenters (p : List β → Mix (Fin n)) (he : ∀ h a, Edge (p h) (p (a::h))) (T : ℕ) :
    GapNoiseCoupled.Centers β (Fin n) T (Real.log (n:ℝ)) where
  p := fun h => (p h).val
  q := fun h a => (p (a::h)).val
  prior_nonneg := fun h => (p h).property.1
  prior_sum := fun h => (p h).property.2
  post_nonneg := fun h a => (p (a::h)).property.1
  post_sum := fun h a => (p (a::h)).property.2
  support := (tree_data p he).1
  budget := fun h _ => (tree_data p he).2 h

def noisyX (hist : List β → FrontHistory.Hist n)
    (pref : ∀ h a, FrontHistory.Prefix h.length (hist h) (hist (a::h))) (hi lo : ℝ) (T : ℕ) :=
  noiseCenters (treeX hist hi) (fun h a => (tree_edges hist pref hi lo h a).1) T

def noisyY (hist : List β → FrontHistory.Hist n)
    (pref : ∀ h a, FrontHistory.Prefix h.length (hist h) (hist (a::h))) (hi lo : ℝ) (T : ℕ) :=
  noiseCenters (treeY hist lo) (fun h a => (tree_edges hist pref hi lo h a).2) T

#print axioms tree_edges
#print axioms tree_noise
end Paper01.GapExecCenter
