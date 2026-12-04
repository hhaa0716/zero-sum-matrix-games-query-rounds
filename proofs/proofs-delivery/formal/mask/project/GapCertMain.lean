import GapCertAccuracy
import GapCertActual

/-! An a posteriori, paid, original-model local saddle-gap validator. -/
namespace Paper01.GapCertMain
open Finset MeasureTheory ProbabilityTheory Upper.IntervalSolver
open GapCertSampling GapCertQueries GapCertAccuracy GapCertGap GapCertActual
noncomputable section
variable {n : ℕ} [NeZero n] {K : Type*}

def tags (I J : Finset (Fin n)) (p q : Mix (Fin n)) (τ δ : ℝ) (u : unitInterval)
    (b : Fin 4) := sample ((laws I J p q) b) τ δ u

def outgoing (I J : Finset (Fin n)) (p q : Mix (Fin n)) (τ δ : ℝ) (u : unitInterval) :
    Finset (Cell n) :=
  let z := tags I J p q τ δ u
  fresh I J (z 2) (z 3) (z 0) (z 1)

/-- Even on a failed tape the extra algorithm makes one paid batch. -/
theorem resource (I J : Finset (Fin n)) (p q : Mix (Fin n)) (τ δ : ℝ) (u : unitInterval)
    (A : Cell n → K) :
    let tr := runOne (outgoing I J p q τ δ u) A
    tr.length = 1 ∧ Adaptive.queryCount tr ≤ 4*n*count n τ δ := by
  have c := charge (outgoing I J p q τ δ u) A
  exact ⟨c.1,c.2.le.trans (square_cost _ _ _ _ _ _)⟩

/-- The left-hand gap uses only the paid transcript and earlier cached answers;
the right-hand gap being certified is defined on the true unknown matrix. -/
def Pass (I J : Finset (Fin n)) (p q : Mix (Fin n)) (ρ τ δ : ℝ) (u : unitInterval)
    (f : K → ℝ) (A : Cell n → K) : Prop :=
  let z := tags I J p q τ δ u
  let tr := runOne (outgoing I J p q τ δ u) A
  let D := reconstruct I J f (fun w => A w.val) tr
  let M := fun i j => f (A (i,j))
  ∀ a b : Mix (Fin n), tailMass I a ≤ ρ → tailMass J b ≤ ρ →
    |(linear a (est D I J q.val (z 0) (z 1)) -
         linear b (est (fun j i => D i j) J I p.val (z 2) (z 3))) -
       (linear a (fullMean M q.val) - linear b (fullMean (fun j i => M i j) p.val))| ≤
      4*ρ*τ

theorem from_good (I J : Finset (Fin n)) (p q : Mix (Fin n)) {ρ τ δ : ℝ}
    (ht : 0 ≤ τ) (hp : tailMass I p ≤ ρ) (hq : tailMass J q ≤ ρ)
    (f : K → ℝ) (A : Cell n → K) (u : unitInterval)
    (hg : Good (boards (fun i j => f (A (i,j)))) (laws I J p q) τ δ u) :
    Pass I J p q ρ τ δ u f A := by
  let z := tags I J p q τ δ u
  have h := paid I J p.val q.val (z 2) (z 3) (z 0) (z 1) f A
  have acc := on_good (fun i j => f (A (i,j))) I J p q ht hp hq u hg
  dsimp only [Pass,outgoing]
  rw [h.2.2.1,h.2.2.2]
  exact acc

/-- Conditioning on any finite measurable prior history, including the
record that selected the proposed local pair, preserves the stated success rate. -/
theorem adaptive {Ω H : Type*} [MeasurableSpace Ω] [Fintype H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : Ω → H) (seed : Ω → unitInterval)
    (hh : Measurable hist) (hs : Measurable seed) (law : μ.map seed = volume)
    (ind : IndepFun hist seed μ)
    (I J : H → Finset (Fin n)) (p q : H → Mix (Fin n))
    (f : K → ℝ) (A : Cell n → K) (bd : ∀ i j, f (A (i,j)) ∈ Set.Icc 0 1)
    {ρ τ δ : ℝ} (hp : ∀ h, tailMass (I h) (p h) ≤ ρ)
    (hq : ∀ h, tailMass (J h) (q h) ≤ ρ) (ht : 0 < τ) (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1-δ ≤ μ.real E ∧ ∀ ω ∈ E,
      Pass (I (hist ω)) (J (hist ω)) (p (hist ω)) (q (hist ω)) ρ τ δ (seed ω) f A := by
  let M : Board n := fun i j => f (A (i,j))
  have bounded : ∀ b i j, boards M b i j ∈ Set.Icc 0 1 := by
    intro b i j
    fin_cases b <;> first | exact bd i j | exact bd j i
  let W (h : H) := laws (I h) (J h) (p h) (q h)
  have joint := adaptiveFour μ hist seed hh hs law ind (fun _ => boards M) W
    (fun _ => bounded) ht hd hd1
  exact ⟨_,joint.1,joint.2,fun ω hω => from_good _ _ _ _ ht.le (hp _) (hq _) f A _ hω⟩

#print axioms resource
#print axioms adaptive
end
end Paper01.GapCertMain
