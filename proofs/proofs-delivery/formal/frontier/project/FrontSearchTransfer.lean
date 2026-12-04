import FrontTransfer

/-! A strategy computed from the simulator can concentrate on the hidden
terminal row only rarely. Outside this event and a transcript collision,
the strong game defeats the capped decoder on this tape. -/
namespace Paper01.FrontTransfer

open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open BinaryReduction.WholeWindow MeasureTheory Finset
open scoped Classical

variable {n : ℕ} [NeZero n] {W : Type*} [Fintype W]

def SearchHard (A : W → MatrixInput n) (R : ℕ) (s rho tail : ℝ) : Prop :=
  ∀ (B : ℕ) (ask : Rule (Cell n) ℚ)
    (read : Transcript (Cell n) ℚ → Output .gap n),
    ((univ.filter (fun w => Good (A w) s .gap
      (read (cappedTrace ask B R (A w))))).card : ℝ) ≤
      ((B : ℝ) * rho + tail) * Fintype.card W

/-- The large-coordinate requirement on the true table is transported to
the simulated output only on collision-free tapes. -/
theorem searchHard_of_sim (A : W → MatrixInput n) (last : W → Fin n)
    (R : ℕ) (s rho tail γ : ℝ)
    (forces : ∀ w (out : Output .gap n), Good (A w) s .gap out →
      γ ≤ out.1.weight (last w))
    (simulates : ∀ (B : ℕ) (ask : Rule (Cell n) ℚ),
      ∃ (bad : Finset W) (sim : W → Transcript (Cell n) ℚ),
      (bad.card : ℝ) ≤ (Fintype.card W : ℝ) * B * rho ∧
      (∀ w ∉ bad, cappedTrace ask B R (A w) = sim w) ∧
      ∀ read : Transcript (Cell n) ℚ → Output .gap n,
        ((univ.filter (fun w => γ ≤ (read (sim w)).1.weight (last w))).card : ℝ) ≤
          tail * Fintype.card W) :
    SearchHard A R s rho tail := by
  classical
  intro B ask read
  obtain ⟨bad,sim,hit,eq,rare⟩ := simulates B ask
  apply NearRiskCore.search_bound bad
    (univ.filter (fun w => γ ≤ (read (sim w)).1.weight (last w)))
  · calc
      _ ≤ (Fintype.card W : ℝ) * B * rho := hit
      _ = _ := by ring
  · exact rare read
  · intro w hw hbad
    rw [eq w hbad] at hw
    exact mem_filter.mpr ⟨mem_univ _, forces w _ hw⟩

variable [Nonempty W]

theorem required_search (A : W → MatrixInput n) (R : ℕ) (s rho tail : ℝ)
    (bounded : ∀ w, Allowed .rational (A w)) (hard : SearchHard A R s rho tail)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℝ) (h : HasAlgorithm (n:=n) μ .rational .gap s R q) :
    (7/12 : ℝ) ≤ (⌈12*q⌉₊ : ℝ)*rho + tail := by
  classical
  obtain ⟨ask, read, perf⟩ := h
  have hp (w : W) := perf (A w) (bounded w)
  apply RandomTransfer.average_after_capping μ ask (fun w (p : Cell n) => A w p.1 p.2) R
    (fun w ω tr => Good (A w) s .gap (read ω tr)) q
  · exact fun w => (hp w).mcost
  · exact fun w => (hp w).icost
  · exact fun w => (hp w).cost
  · exact fun w => (hp w).mwin
  · exact fun w => (hp w).win
  · exact fun ω => hard _ (ask ω) (read ω)

theorem impossible_search (A : W → MatrixInput n) (R : ℕ) (s rho tail : ℝ)
    (bounded : ∀ w, Allowed .rational (A w)) (hard : SearchHard A R s rho tail)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℝ) (unlikely : (⌈12*q⌉₊ : ℝ)*rho + tail < 7/12) :
    ¬HasAlgorithm (n:=n) μ .rational .gap s R q :=
  fun h => (not_le_of_gt unlikely) (required_search A R s rho tail bounded hard μ q h)

#print axioms searchHard_of_sim
#print axioms impossible_search
end Paper01.FrontTransfer
