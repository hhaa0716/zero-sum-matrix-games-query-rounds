import M5Table
import M5Real
import C5Separation

/- Interface lemmas for the fifth-edition manuscript. No new input to the base results. -/
namespace PaperFifth
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver
open BinaryReduction.WholeWindow MeasureTheory Filter Real Finset
open Review.Manuscript
noncomputable section
variable {n : ℕ} [NeZero n]

/-- The lower and upper endpoints in the paper, expanded to finite sums. -/
def low (A : MatrixInput n) (x : HiddenPath.Search.Mixed (Fin n)) : ℝ :=
  univ.inf' univ_nonempty (fun j => ∑ i, x.weight i * (A i j:ℝ))

def high (A : MatrixInput n) (y : HiddenPath.Search.Mixed (Fin n)) : ℝ :=
  univ.sup' univ_nonempty (fun i => ∑ j, y.weight j * (A i j:ℝ))

theorem interval (A : MatrixInput n) (x y : HiddenPath.Search.Mixed (Fin n)) :
    low A x ≤ gameValue (fun i j => (A i j:ℝ)) ∧
    gameValue (fun i j => (A i j:ℝ)) ≤ high A y := by
  apply bounds_value (x:=Paper01.Upper.OutputMatch.upperModelStrategy x)
    (y:=Paper01.Upper.OutputMatch.upperModelStrategy y)
  · intro j
    exact inf'_le (fun j => ∑ i, x.weight i * (A i j:ℝ)) (mem_univ j)
  · intro i
    exact le_sup' (fun i => ∑ j, y.weight j * (A i j:ℝ)) (mem_univ i)

theorem sameRun (A : MatrixInput n) (s z : ℝ) (x y : HiddenPath.Search.Mixed (Fin n)) :
    Good A s .both (z,x,y) ↔
    |z-gameValue (fun i j => (A i j:ℝ))| ≤ s/2 ∧ high A y-low A x ≤ s := by
  rfl

/-- The tape, rule and decoder precede the choice of A. The same observation
    supplies both guarantees. The path budget is the number of distinct cells. -/
def delivered (n : ℕ) [NeZero n] (D : InputClass) (s : ℝ) (R : ℕ) (q : ℝ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (m : MeasurableSpace Ω), letI := m
  ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ MeasurableSingletonClass Ω ∧
  ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → History n → Output .both n),
    ∀ A : MatrixInput n, Allowed D A →
      (∀ w, ((addresses (observe ask R A w)).card:ℝ) ≤ q) ∧
      3/4 ≤ μ.real {w | let o := out w (observe ask R A w); 
                         |o.1-gameValue (fun i j => (A i j:ℝ))| ≤ s/2 ∧
                          high A o.2.2-low A o.2.1 ≤ s}

theorem exportJoint {D : InputClass} {s q : ℝ} {R : ℕ} (h : Complexity.Exact n D s R q) :
    delivered n D s R q := by
  obtain ⟨Ω,f,m,μ,p,u,ask,out,go⟩ := h
  refine ⟨Ω,f,m,μ,p,u,ask,out,?_⟩
  intro A ha
  obtain ⟨cost,success⟩ := go A ha
  refine ⟨fun w => ?_,?_⟩
  · rw [(cost w).1]
    exact (cost w).2
  · exact success

def price (n : ℕ) (s : ℝ) :=
  (n:ℝ)/s^2 * log (1 + min ((n:ℝ)*s^2) (log n/s^2))

omit [NeZero n] in
theorem normalize (n : ℕ) (s : ℝ) : n * Thin.paperF n s = price n s := by
  unfold Thin.paperF price
  ring

/-- Show the lower bound for every feasible expected budget, without
    assuming the infimum is attained. Use one witness for both outputs. -/
theorem uniform {s0 : ℝ} (a : 0<s0) (b : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (s : ℝ), 0<s → s≤s0 →
    (∀ t, (t = .gap ∨ t = .both) → ∀ q, terminates n D t s q → c * price n s ≤ q) ∧
    ∃ R : ℕ, (R:ℝ) ≤ (10:ℝ)^10/s ∧ delivered n D s R ((10:ℝ)^17*price n s) := by
  obtain ⟨c,hc,g⟩ := strategies a b
  refine ⟨c,hc,?_⟩
  filter_upwards [g] with m h
  intro nz D s hs ht
  obtain ⟨lower,R,e,k⟩ := h D s hs ht
  rw [← normalize]
  refine ⟨?_,R,k,exportJoint e⟩
  intro t ok q alg
  apply (lower t ok).1.trans
  exact csInf_le (s:={p | terminates m D t s p})
    ⟨0,fun _ hp => positiveBudget (toStable hp)⟩ alg

/-- A comparator evaluated on the input is not an argument of the algorithm. -/
theorem realValues (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (ht : s<1) :
    Bandit.RealInput.Estimates n s ⌈1000000*(n:ℝ)/s^2⌉₊
      (3000003*min ((n:ℝ)^2) (n/s^2)) :=
  Bandit.RealInput.proposition17 n hs ht

/-- The unnumbered varying-accuracy corollary in the same stopping model. -/
theorem ratio {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) {σ : ℕ → ℝ}
    (good : ∀ᶠ n : ℕ in atTop, 0 < σ n ∧ σ n ≤ s0)
    (speed : Tendsto (fun n : ℕ => (n:ℝ)*(σ n)^2) atTop atTop)
    (D : InputClass) (t : BinaryReduction.WholeWindow.Task) (ht : t = .gap ∨ t = .both) :
    Tendsto (fun n => Q n D t (σ n) / Q n D .value (σ n)) atTop atTop :=
  Complexity.divergence h0 h1 good speed sandwich sandwich D D ht

#check ratio
#print axioms ratio
#check interval
#print axioms interval
#check sameRun
#print axioms sameRun
#check exportJoint
#print axioms exportJoint
#check normalize
#print axioms normalize
#check uniform
#print axioms uniform
#check realValues
#print axioms realValues
#print low
#print high
#print delivered
#print price
#print Paper01.NearModel.Good
#print Paper01.Upper.IntervalSolver.gameValue
#print Bandit.steps
end
end PaperFifth
