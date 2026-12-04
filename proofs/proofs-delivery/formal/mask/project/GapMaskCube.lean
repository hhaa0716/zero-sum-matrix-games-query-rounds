import GapMaskAverage
import GapMaskProbe
import AdaptiveTranscript

/-! Binary boards and local-evaluator transcripts for the first-tier
query obstruction. The local polytopes and the evaluator may be chosen
after any finite history, and the private tape may be arbitrary. -/
open MeasureTheory
namespace Paper01.GapMaskCube
open Adaptive Finset
open scoped Classical
noncomputable section
variable {I J : Type*} {H : ℕ}

abbrev Bits (I J : Type*) := I × J → Bool
abbrev History (I J : Type*) := Transcript (I × J) ℚ

def table (θ : Bits I J) (c : I × J) : ℚ := if θ c then 1 else 0

def matrix (θ : Bits I J) (i : I) (j : J) : ℝ := (table θ (i,j) : ℝ)

theorem binary (θ : Bits I J) : GapMaskProbe.Binary (matrix θ) := by
  intro i j
  cases h : θ (i,j) <;> simp [matrix,table,h]

theorem bit_of_eq {θ φ : Bits I J} (c : I × J)
    (h : matrix θ c.1 c.2 = matrix φ c.1 c.2) : θ c = φ c := by
  rcases c with ⟨i,j⟩
  cases ht : θ (i,j) <;> cases hf : φ (i,j) <;> simp_all [matrix,table]

/-- The tiers, tail bounds, and arbitrary numerical evaluator are
functions of the same observed transcript. -/
structure Report (I J : Type*) (H : ℕ) where
  rows : Fin (H+1) → Set I
  cols : Fin (H+1) → Set J
  cap : Fin (H+1) → ℝ
  eval : (I → ℝ) → (J → ℝ) → ℝ

variable [Fintype I] [Fintype J]

def Report.strip (r : Report I J H) : Finset (I × J) :=
  univ.filter (fun c => c.1 ∈ r.rows 0 ∨ c.2 ∈ r.cols 0)

def Report.good (r : Report I J H) (θ : Bits I J) (η : ℝ) : Prop :=
  GapMaskProbe.Accurate r.rows r.cols r.cap (matrix θ) r.eval η

def Report.valid (r : Report I J H) (η : ℝ) : Prop :=
  Monotone r.rows ∧ Monotone r.cols ∧ (r.rows 0).Nonempty ∧ (r.cols 0).Nonempty ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ k, t ≤ r.cap k) ∧ 2*η < t

theorem Report.agree (r : Report I J H) {η : ℝ} (valid : r.valid η)
    {θ φ : Bits I J} (gθ : r.good θ η) (gφ : r.good φ η)
    (c : I × J) (hc : c ∈ r.strip) : θ c = φ c := by
  obtain ⟨hr,hc',nr,nc,t,ht,ht1,hb,sep⟩ := valid
  apply bit_of_eq
  exact GapMaskProbe.strips_agree hr hc' nr nc ht ht1 hb sep
    (binary θ) (binary φ) gθ gφ c.1 c.2 (mem_filter.mp hc).2

#print axioms Report.agree
end
end Paper01.GapMaskCube
