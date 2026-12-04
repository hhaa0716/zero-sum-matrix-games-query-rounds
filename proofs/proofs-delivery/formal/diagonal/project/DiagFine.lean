import DiagWindowExecution
import DiagTrialProbability
import DiagParamFacts
import FrontUpperBridge

/-! Fine scalar refinement of a previously computed estimate. For fixed
coarse estimate c the rule only sees its tape and the queried transcript.
The always-valid resource bound permits composition with a fallible pilot. -/
namespace Paper01.DiagFine
open DiagParams Upper.IntervalSolver MeasureTheory Adaptive PathCollision ValueQueryModel
open BinaryReduction WholeWindow FrontHistLocal
noncomputable section

abbrev Tape (n : ℕ) := DiagWindowExecution.Tape (steps n)
abbrev law (n : ℕ) := DiagWindowExecution.law (steps n)

def rule (n : ℕ) [NeZero n] (hL : 1<L n) (c : ℝ) (z : Tape n) : Rule (Cell n) ℚ :=
  DiagWindowExecution.rule (params n hL) (l n) (intervals n) (steps n)
    (c-coarse n/2) (c+coarse n/2) z

def out (n : ℕ) [NeZero n] (hL : 1<L n) (c : ℝ) (z : Tape n)
    (tr : Transcript (Cell n) ℚ) : ℝ :=
  DiagWindowExecution.out (params n hL) (l n) (intervals n) (steps n)
    (c-coarse n/2) (c+coarse n/2) z tr

theorem bounds (n : ℕ) [NeZero n] (hL : 1<L n) (c : ℝ) (A : MatrixInput n)
    (hA : Allowed .rational A) :
    let tr := observe (rule n hL c) (2*steps n) A
    let v := gameValue (fun i j => (A i j:ℝ))
    Measurable (fun z => queryCount (tr z)) ∧
    (∀ z, queryCount (tr z) ≤ finePaid n) ∧
    (∀ p : ℝ → Prop, MeasurableSet {z | p (out n hL c z (tr z))}) ∧
    (|c-v| ≤ coarse n/2 → (11/12:ℝ) ≤ (law n).real {z | |out n hL c z (tr z)-v| ≤ s n/2}) := by
  dsimp only
  let board : FrontTwoBatch.Board n := fun p => A p.1 p.2
  let P := params n hL
  let M := intervals n
  let T := steps n
  let lo := c-coarse n/2
  let hi := c+coarse n/2
  have res := DiagWindowExecution.resources P (l n) M T lo hi board
  refine ⟨res.1, fun z => (res.2.1 z).2, res.2.2, ?_⟩
  intro good
  have Aunit (i j : Fin n) : mat board i j ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨lo',hi'⟩ := allowed_bounded hA i j
    change (0:ℝ) ≤ (A i j:ℝ) ∧ (A i j:ℝ) ≤ 1
    exact ⟨by exact_mod_cast lo',by exact_mod_cast hi'⟩
  change |c-gameValue (mat board)| ≤ coarse n/2 at good
  obtain ⟨gl,gr⟩ := abs_le.mp good
  have xl : lo ≤ gameValue (mat board) := by dsimp only [lo]; linarith
  have xr : gameValue (mat board) ≤ hi := by dsimp only [hi]; linarith
  have trial (v : ℝ) := DiagTrialProbability.success P board Aunit (a n) v (xi n)
    (a_pos hL) (a_le_quarter hL) (e_pos hL) rfl rfl (xi_pos n) (xi_lt_one n) rfl rfl rfl
  have h := DiagWindowExecution.success P (l n) M T lo hi ((T:ℝ)*(6*xi n)) board Aunit
    (intervals_pos hL) (e_pos hL).le xl xr trial
  have conf : (11/12:ℝ) ≤ 1-((M:ℝ)+1)*((T:ℝ)*(6*xi n)) := by
    dsimp only [T,M]
    linarith only [error_bound n]
  have eq : (hi-lo)/(2*(M:ℝ)) = (coarse n / (M:ℝ))/2 := by
    dsimp only [hi,lo]
    ring
  apply (conf.trans h).trans (measureReal_mono ?_)
  intro z hz
  change |DiagWindowExecution.out P (l n) M T lo hi z
    (DiagWindowExecution.transcript P (l n) M T lo hi board z)-gameValue (mat board)| ≤ _ at hz ⊢
  rw [eq] at hz
  have prec := precision hL
  change coarse n/(M:ℝ)+2*P.e ≤ s n at prec
  linarith only [hz,prec]

#print axioms bounds
end
end Paper01.DiagFine

