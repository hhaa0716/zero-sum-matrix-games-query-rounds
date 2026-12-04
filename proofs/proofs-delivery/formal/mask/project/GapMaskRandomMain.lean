import GapMaskRandomRead
import GapMaskRandomLaw
import GapMaskOccupancy

/-! A one-paid-batch lower bound for estimating the value of the actual
randomly restricted game. The fixed input is chosen before the tape.
All entries in a tape-dependent set of columns may be read for free. -/
open MeasureTheory
namespace Paper01.GapMaskRandomMain
open BinaryReduction.FrontTwoBatch FrontHistLocal GapCutLocal Finset
open scoped Classical
noncomputable section
variable {n H d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- All choices in this structure, including pool labels and free column
labels, may share the tape. Paid addresses can also use all free answers. -/
structure LocalProblem (Ω : Type*) (n H : ℕ) where
  P : Ω → Fin (H+1) → Set (Fin n)
  Q : Ω → Fin (H+1) → Set (Fin n)
  b : Fin (H+1) → ℝ
  pm : ∀ ω, Monotone (P ω)
  qm : ∀ ω, Monotone (Q ω)
  pn : ∀ ω, (P ω 0).Nonempty
  qn : ∀ ω, (Q ω 0).Nonempty
  bn : ∀ k, 0 ≤ b k
  free : Ω → Finset (Fin n)
  ask : Ω → Board n → List (Cell n)
  out : Ω → Board n → List (Cell n × ℚ) → ℝ

def solution (L : LocalProblem Ω n H) (A : Board n) (ω : Ω) :=
  solve (mat A) (L.P ω) (L.Q ω) L.b (L.pm ω) (L.qm ω) (L.pn ω) (L.qn ω) L.bn

def good (L : LocalProblem Ω n H) (A : Board n) (η : ℝ) : Set Ω :=
  {ω | |GapMaskRandomRead.estimate (L.free ω) (L.ask ω) (L.out ω) A -
        (solution L A ω).w| ≤ η}

def Binary (A : Board n) := ∀ a, A a = 0 ∨ A a = 1

theorem grouped (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : LocalProblem Ω n H) (tag : Fin n → Fin m)
    (hit : Fin m → Set Ω) (e β η q f : ℝ)
    (witness : ∀ g ω, ω ∈ hit g → ∃ i ∈ L.P ω 0, tag i = g)
    (hm : ∀ g, MeasurableSet (hit g)) (hw : ∀ g, 1-e ≤ μ.real (hit g))
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (blo : ∀ k, β ≤ L.b k) (sep : 2*η < β)
    (correct : ∀ A, Binary A → MeasurableSet (good L A η) ∧ (2/3:ℝ) ≤ μ.real (good L A η))
    (free_bound : ∀ ω, ((L.free ω).card : ℝ) ≤ f)
    (paid_bound : ∀ ω, (GapMaskRandomRead.charged (L.free ω) (L.ask ω) : ℝ) ≤ q) :
    (m:ℝ)*n*(1/3-e)-m*f ≤ q := by
  classical
  let G (g : Fin m) (j : Fin n) := good L (GapMaskRandomBoard.strong tag g j) η
  let W (_g : Fin m) (j : Fin n) := good L (GapMaskRandomBoard.weak j) η
  have sg (g : Fin m) (j : Fin n) := correct _ (GapMaskRandomBoard.strong_binary tag g j)
  have sw (j : Fin n) := correct _ (GapMaskRandomBoard.weak_binary j)
  have cardBound (ω : Ω) :
      ((univ.filter (fun z : Fin m × Fin n =>
        ω ∈ G z.1 z.2 ∧ ω ∈ W z.1 z.2 ∧ ω ∈ hit z.1)).card : ℝ)
          ≤ q+(Fintype.card (Fin m) : ℝ)*f := by
    let shown := GapMaskRandomRead.exposed tag (L.free ω) (L.ask ω)
    have sub : (univ.filter (fun z : Fin m × Fin n =>
        ω ∈ G z.1 z.2 ∧ ω ∈ W z.1 z.2 ∧ ω ∈ hit z.1)) ⊆ shown := by
      intro z hz
      obtain ⟨hg,hl,hp⟩ := (mem_filter.mp hz).2
      by_contra absent
      have eq := GapMaskRandomRead.estimate_eq tag (L.free ω) (L.ask ω) (L.out ω) z.1 z.2 absent
      have high := GapMaskRandomBoard.strong_w tag z.1 z.2 (L.pm ω)
        (witness _ _ hp) L.bn (solution L _ ω)
      have low := GapMaskRandomBoard.weak_w z.2 (L.qm ω) (L.qn ω) b0 b1 blo (solution L _ ω)
      change |GapMaskRandomRead.estimate (L.free ω) (L.ask ω) (L.out ω) _ -
        (solution L (GapMaskRandomBoard.strong tag z.1 z.2) ω).w| ≤ η at hg
      change |GapMaskRandomRead.estimate (L.free ω) (L.ask ω) (L.out ω) _ -
        (solution L (GapMaskRandomBoard.weak z.2) ω).w| ≤ η at hl
      rw [eq,high] at hg
      linarith [(abs_le.mp hg).1,(abs_le.mp hl).2]
    have bound := (card_le_card sub).trans (GapMaskRandomRead.card_exposed_paid tag (L.free ω) (L.ask ω))
    have co : ((univ.filter (fun z : Fin m × Fin n =>
        ω ∈ G z.1 z.2 ∧ ω ∈ W z.1 z.2 ∧ ω ∈ hit z.1)).card : ℝ) ≤
        (m:ℝ)*(L.free ω).card + GapMaskRandomRead.charged (L.free ω) (L.ask ω) := by
      exact_mod_cast bound
    rw [Fintype.card_fin]
    linarith [mul_le_mul_of_nonneg_left (free_bound ω) (show 0 ≤ (m:ℝ) by positivity),paid_bound ω]
  simpa using GapMaskRandomLaw.lower μ G W hit e q f
    (fun g j => (sg g j).1) (fun _ j => (sw j).1) hm
    (fun g j => (sg g j).2) (fun _ j => (sw j).2) hw cardBound

/-- A concrete iid first pool on an arbitrary private probability space.
The free column set may in particular contain all sampled columns. -/
theorem iid_single [NeZero n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : LocalProblem Ω n H) (d : ℕ) (hd : 16 ≤ d) (dn : d ≤ n)
    (read : Ω → Fin d → Fin n) (mr : Measurable read)
    (uniform_draws : μ.map read = (volume : Measure unitInterval).map (GapMaskOccupancy.pool n d))
    (included : ∀ ω k, read ω k ∈ L.P ω 0)
    (β η q : ℝ) (b0 : 0 ≤ β) (b1 : β ≤ 1) (blo : ∀ k, β ≤ L.b k) (sep : 2*η < β)
    (correct : ∀ A, Binary A → MeasurableSet (good L A η) ∧ (2/3:ℝ) ≤ μ.real (good L A η))
    (free_bound : ∀ ω, 16*(L.free ω).card ≤ n)
    (paid_bound : ∀ ω, (GapMaskRandomRead.charged (L.free ω) (L.ask ω) : ℝ) ≤ q) :
    (n:ℝ)*d/256 ≤ q := by
  let m := d/16
  have hm : 0 < m := by dsimp [m]; omega
  have mn : 2*m ≤ n := by dsimp [m]; omega
  have md : 16*m ≤ d := by dsimp [m]; omega
  have dm : d ≤ 32*m := by dsimp [m]; omega
  let tag := GapMaskOccupancy.tag (n:=n) hm
  let hit (g : Fin m) : Set Ω := {ω | ∃ k, tag (read ω k) = g}
  have hitLaw (g : Fin m) := GapMaskOccupancy.hit_of_law μ read mr uniform_draws hm mn md g
  have lower := grouped μ L tag hit (1/9) β η q ((n:ℝ)/16)
    (by intro g ω h; obtain ⟨k,hk⟩ := h; exact ⟨_,included ω k,hk⟩)
    (fun g => (hitLaw g).1)
    (fun g => le_trans (by norm_num : 1-(1/9:ℝ) ≤ 8/9) (hitLaw g).2)
    b0 b1 blo sep correct
    (by intro ω; have h : (16:ℝ)*(L.free ω).card ≤ n := by exact_mod_cast free_bound ω
        linarith) paid_bound
  have ratio : (d:ℝ) ≤ 32*m := by exact_mod_cast dm
  have nonneg : 0 ≤ (m:ℝ)*n := by positivity
  nlinarith only [lower,nonneg,
    mul_le_mul_of_nonneg_left ratio (show 0 ≤ (n:ℝ) by positivity)]

#print axioms grouped
#print axioms iid_single
end
end Paper01.GapMaskRandomMain
