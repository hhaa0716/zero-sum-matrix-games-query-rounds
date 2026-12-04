import Endpoint14.SquareDensity
import Endpoint14.LayoutIndices

/-! A common, publicly specified promise for all the binary n-by-n inputs
of the construction, followed by its arbitrary-random-tape query bound. -/
namespace Endpoint14.SquareAdmissible

open Phase SquareLayout PhysicalTree PhysicalLower PrefixCount Density
  TreeSparsity PaperParameters Paper01.Adaptive ReplayPhase MeasureTheory
open scoped Classical
universe u

abbrev Matrix (n : ℕ) := Fin n → Fin n → ℚ

structure Allowed {n : ℕ} (rr cc : Fin (n/2)) (rowPhase colPhase : Fin n → Bool)
    (lo hi : ℚ) (A : Matrix n) : Prop where
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  logical : ∃ B : Fin (n/2) → Fin (n/2) → Entry,
    (∀ j, (Finset.univ.filter (fun i => B i j ≠ .zero)).card ≤ 3) ∧
    ∀ i j b c, A (pairIndex i b) (pairIndex j c) = bit (B i j) b c
  extraRow : ∀ i, n/2 ≤ i.val/2 → ∀ j, A i j = A (pairIndex rr false) j
  extraCol : ∀ j, n/2 ≤ j.val/2 → ∀ i, A i j = A i (pairIndex cc false)
  flips : ∀ j, (∑ i, if A i j ≠ bit .zero (rowPhase i) (colPhase j) then 1 else (0:ℕ)) ≤ 3
  rows : ∀ i, lo ≤ avg (A i) ∧ avg (A i) ≤ hi
  cols : ∀ j, lo ≤ avg (fun i => A i j) ∧ avg (fun i => A i j) ≤ hi

def path {n : ℕ} (A : Matrix n) (ask : Rule (Fin n × Fin n) ℚ) (T : ℕ) :=
  run ask (fun _ q => A q.1 q.2) T

/-- All rules and decoders depend only on the tape and the observed
records. The success guarantee and the measurability of the paid cost
are stated on each true promised input. -/
def LowerFor (n : ℕ) (C x : ℝ) (T : ℕ) (promise : Matrix n → Prop) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (Fin n × Fin n) ℚ) (out : Ω → Transcript (Fin n × Fin n) ℚ → ℝ)
    (rounds : ℕ), rounds ≤ T →
    (∀ A, promise A → ∀ v, HiddenPath.HasValue A v →
      (∃ S : Set Ω, MeasurableSet S ∧ (2:ℝ)/3 ≤ μ.real S ∧
        ∀ ω ∈ S, |out ω (path A (ask ω) rounds) - (v:ℝ)| ≤ 1/(2*x)) ∧
      (∀ h : ℕ, MeasurableSet {ω | distinctQueries (path A (ask ω) rounds) ≤ h}) ∧
      Integrable (fun ω => (distinctQueries (path A (ask ω) rounds) : ℝ)) μ) →
    ∃ A v, promise A ∧ HiddenPath.HasValue A v ∧
      C*(n:ℝ)*x^3 < ∫ ω, (distinctQueries (path A (ask ω) rounds) : ℝ) ∂μ

noncomputable section

theorem finite_hard {C x y η : ℝ} {n a k R m g cap : ℕ}
    (ok : Ready C x y η n a k R m g cap) :
    ∃ rr cc rowPhase colPhase lo hi, ((hi-lo:ℚ):ℝ) ≤ (1+η)/x ∧
      LowerFor.{u} n C x (2^a*(k+1)) (Allowed rr cc rowPhase colPhase lo hi) := by
  classical
  let K := Fintype.card (CoreCol a k m)
  have rf : Fintype.card (RowBase a k R g) ≤ n/2 := by
    rw [layout_rows_card]
    have := ok.rowSpace
    omega
  have cf : K+g ≤ n/2 := by
    dsimp only [K]
    rw [layout_cols_card]
    exact ok.colSpace
  let row := rowMap rf
  let col := colMap ok.units cf
  let A (b : Bool) (w : World a k R m) := square row col w b
  obtain ⟨rr,hrr⟩ := logicalRow_surjective (.inl none : RowBase a k R g) rf (.inl none)
  obtain ⟨cc,hcc⟩ := logicalCol_surjective ok.units cf (.inr ⟨0,ok.units⟩)
  let lo := DensityEstimate.lo n K
  let hi := DensityEstimate.hi n K g
  let allowed := Allowed rr cc (fun i => (row i).2) (fun j => (col j).2) lo hi
  have member (b : Bool) (w : World a k R m) : allowed (A b w) := by
    have hn : 0 < n := (by decide : 0 < 2).trans_le ok.dimension
    have dn := SquareDensity.enclosed (n:=n) hn ok.units rf cf w b
    refine ⟨fun i j => physical_binary w b g _ _, ?_,?_,?_,?_,dn.1,dn.2⟩
    · refine ⟨LogicalSupport.board w b ok.units rf cf,
        LogicalSupport.column_support w b ok.units rf cf,?_⟩
      intro i j p q
      change physical w b g (rowMap rf (pairIndex i p)) (colMap ok.units cf (pairIndex j q)) = _
      simp only [rowMap,colMap,paired_pairIndex]
      rfl
    · intro i odd j
      change physical w b g (rowMap rf i) (col j) =
        physical w b g (rowMap rf (pairIndex rr false)) (col j)
      simp only [rowMap,paired_unpaired _ _ i odd,paired_pairIndex,hrr]
    · intro j odd i
      change physical w b g (row i) (colMap ok.units cf j) =
        physical w b g (row i) (colMap ok.units cf (pairIndex cc false))
      simp only [colMap,paired_unpaired _ _ j odd,paired_pairIndex,hcc]
    · exact layout_flips w b row col (rowMap_nonpad_inj rf)
  have valueA (b : Bool) (w : World a k R m) :
      HiddenPath.HasValue (A b w) (value a k g b) :=
    square_value row col (rowMap_surjective rf) (colMap_surjective ok.units cf) ok.alphabet w b
  refine ⟨rr,cc,(fun i => (row i).2),(fun j => (col j).2),lo,hi,?_,?_⟩
  · simpa only [Rat.cast_sub] using SquareDensity.paper_width ok
  intro Ω _ μ _ ask out rounds early good
  have per (b : Bool) (w : World a k R m) := good (A b w) (member b w) _ (valueA b w)
  choose S measurable win correct using (fun b w => (per b w).1)
  obtain ⟨b,w,_,_,cost⟩ := square_expected μ row col (rowMap_surjective rf)
    (colMap_surjective ok.units cf) ask out rounds cap early ok.capPos ok.buckets ok.alphabet
    ok.conflict (1/(2*x)) ok.accuracy S measurable win correct
    (fun b w => (per b w).2.1 cap) (fun b w => (per b w).2.2)
  exact ⟨A b w,_,member b w,valueA b w,ok.budget.trans_lt cost⟩

end
end Endpoint14.SquareAdmissible
