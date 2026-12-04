import GapInterDefs
import DiagFiniteUpper

/-! Use a finer pilot estimate, keeping the existing valid confidence
parameters and fine-trial kernels. All trials use the same conditional
window derived from the completed first-stage transcript. -/
namespace Paper01.GapInterFinite
open MeasureTheory Adaptive PathCollision ValueQueryModel Upper.IntervalSolver
open BinaryReduction WholeWindow FrontHistLocal DiagParams
noncomputable section

variable {n : ℕ}

theorem pilot_bounds (hx : 1 < L n) :
    0 < GapInterCost.pilot n ∧ GapInterCost.pilot n ≤ coarse n := by
  have pos : 0 < L n := by linarith
  have rpos := Real.rpow_pos_of_pos pos (3/4 : ℝ)
  have spos := Real.sqrt_pos.mpr pos
  refine ⟨one_div_pos.mpr rpos, ?_⟩
  apply one_div_le_one_div_of_le spos
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)

theorem mesh_le (hx : 1 < L n) : GapInterCost.mesh n ≤ intervals n := by
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pilot_bounds hx).2 (by norm_num)) (s_pos hx).le

theorem mesh_pos (hx : 1 < L n) : 0 < GapInterCost.mesh n :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) (pilot_bounds hx).1) (s_pos hx))

theorem precision (hx : 1 < L n) :
    GapInterCost.pilot n / (GapInterCost.mesh n : ℝ) + 2 * e n ≤ s n := by
  have hm : 0 < (GapInterCost.mesh n : ℝ) := by exact_mod_cast mesh_pos hx
  have bound : 2 * GapInterCost.pilot n ≤ (GapInterCost.mesh n : ℝ) * s n :=
    (div_le_iff₀ (s_pos hx)).mp (Nat.le_ceil _)
  have half : GapInterCost.pilot n / (GapInterCost.mesh n : ℝ) ≤ s n / 2 :=
    (div_le_iff₀ hm).mpr (by nlinarith only [bound])
  unfold e
  linarith

abbrev Tape₀ (n : ℕ) := CrossMain.Seed n (GapInterCost.pilot n)
abbrev law₀ (n : ℕ) [NeZero n] := CrossCoins.law n (CrossParameters.m n (GapInterCost.pilot n))
abbrev law (n : ℕ) [NeZero n] := (law₀ n).prod (DiagFine.law n)

def rule₀ (n : ℕ) [NeZero n] (hx : 1 < L n) (z : Tape₀ n) : Rule (Cell n) ℚ :=
  CrossMain.queryRule (pilot_bounds hx).1 z

def out₀ (n : ℕ) [NeZero n] (hx : 1 < L n) (z : Tape₀ n) (tr : Transcript (Cell n) ℚ) : ℝ :=
  (CrossMain.decoder (pilot_bounds hx).1 z tr).value

def rule₁ (n : ℕ) [NeZero n] (hx : 1 < L n) (c : ℝ) (z : DiagFine.Tape n) :
    Rule (Cell n) ℚ :=
  DiagWindowExecution.rule (params n hx) (l n) (GapInterCost.mesh n) (steps n)
    (c-GapInterCost.pilot n/2) (c+GapInterCost.pilot n/2) z

def out₁ (n : ℕ) [NeZero n] (hx : 1 < L n) (c : ℝ) (z : DiagFine.Tape n)
    (tr : Transcript (Cell n) ℚ) : ℝ :=
  DiagWindowExecution.out (params n hx) (l n) (GapInterCost.mesh n) (steps n)
    (c-GapInterCost.pilot n/2) (c+GapInterCost.pilot n/2) z tr

theorem fine (n : ℕ) [NeZero n] (hx : 1 < L n) (c : ℝ) (A : MatrixInput n)
    (hA : Allowed .rational A) :
    let tr := observe (rule₁ n hx c) (2*steps n) A
    let v := gameValue (fun i j => (A i j:ℝ))
    Measurable (fun z => queryCount (tr z)) ∧
    (∀ z, queryCount (tr z) ≤ GapInterCost.finePaid n) ∧
    (∀ p : ℝ → Prop, MeasurableSet {z | p (out₁ n hx c z (tr z))}) ∧
    (|c-v| ≤ GapInterCost.pilot n/2 →
      (11/12:ℝ) ≤ (DiagFine.law n).real {z | |out₁ n hx c z (tr z)-v| ≤ s n/2}) := by
  dsimp only
  let board : FrontTwoBatch.Board n := fun p => A p.1 p.2
  let P := params n hx
  let M := GapInterCost.mesh n
  let T := steps n
  let lo := c-GapInterCost.pilot n/2
  let hi := c+GapInterCost.pilot n/2
  have res := DiagWindowExecution.resources P (l n) M T lo hi board
  refine ⟨res.1, fun z => (res.2.1 z).2, res.2.2, ?_⟩
  intro good
  have unit (i j : Fin n) : mat board i j ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨low,high⟩ := allowed_bounded hA i j
    change (0:ℝ) ≤ (A i j:ℝ) ∧ (A i j:ℝ) ≤ 1
    exact ⟨by exact_mod_cast low,by exact_mod_cast high⟩
  change |c-gameValue (mat board)| ≤ GapInterCost.pilot n/2 at good
  obtain ⟨gl,gr⟩ := abs_le.mp good
  have xl : lo ≤ gameValue (mat board) := by dsimp only [lo]; linarith
  have xr : gameValue (mat board) ≤ hi := by dsimp only [hi]; linarith
  have trial (v : ℝ) := DiagTrialProbability.success P board unit (a n) v (xi n)
    (a_pos hx) (a_le_quarter hx) (e_pos hx) rfl rfl (xi_pos n) (xi_lt_one n) rfl rfl rfl
  have h := DiagWindowExecution.success P (l n) M T lo hi ((T:ℝ)*(6*xi n)) board unit
    (mesh_pos hx) (e_pos hx).le xl xr trial
  have m_le : (M:ℝ) ≤ intervals n := by exact_mod_cast mesh_le hx
  have nonneg : 0 ≤ (T:ℝ)*(6*xi n) := by positivity [xi_pos n]
  have bb := mul_le_mul_of_nonneg_right (add_le_add_right m_le 1) nonneg
  have conf : (11/12:ℝ) ≤ 1-((M:ℝ)+1)*((T:ℝ)*(6*xi n)) := by
    change (11/12:ℝ) ≤ 1-((M:ℝ)+1)*((steps n:ℝ)*(6*xi n))
    dsimp only [T] at bb
    linarith only [error_bound n,bb]
  have eq : (hi-lo)/(2*(M:ℝ)) = (GapInterCost.pilot n / (M:ℝ))/2 := by
    dsimp only [hi,lo]
    ring
  apply (conf.trans h).trans (measureReal_mono ?_)
  intro z hz
  change |DiagWindowExecution.out P (l n) M T lo hi z
    (DiagWindowExecution.transcript P (l n) M T lo hi board z)-gameValue (mat board)| ≤ _ at hz ⊢
  rw [eq] at hz
  have prec := precision hx
  change GapInterCost.pilot n/(M:ℝ)+2*P.e ≤ s n at prec
  linarith only [hz,prec]

theorem finite_hard (D : InputClass) (n : ℕ) [NeZero n] (hx : 1 < L n) :
    DiagAlgorithm.HardAlgorithm (n:=n) (law n) D .value (s n)
      (GapInterCost.rounds n) (GapInterCost.paid n) := by
  let ready (A : MatrixInput n) (c : ℝ) :=
    |c - gameValue (fun i j => (A i j : ℝ))| ≤ GapInterCost.pilot n / 2
  have hr := DiagonalCoarse.queryRule_correct n (GapInterCost.pilot n)
    (pilot_bounds hx).1 ((pilot_bounds hx).2.trans (coarse_le_one hx))
  apply DiagAlgorithm.hard_algorithm (law₀ n) (DiagFine.law n) D .value
    (s n) (CrossParameters.rounds (GapInterCost.pilot n)) (2 * steps n)
    (CrossParameters.Q n (GapInterCost.pilot n)) (GapInterCost.finePaid n)
    (rule₀ n hx) (out₀ n hx) (rule₁ n hx) (out₁ n hx) ready
  · exact fun A ha z => ((hr A (allowed_bounded ha)).1 z).2
  · intro A ha
    apply (hr A (allowed_bounded ha)).2.1.trans (measureReal_mono ?_)
    exact fun z hz => hz.1
  · exact fun A ha c => (fine n hx c A (allowed_bounded ha)).1
  · exact fun A ha c => (fine n hx c A (allowed_bounded ha)).2.1
  · exact fun A ha c => (fine n hx c A (allowed_bounded ha)).2.2.1 _
  · exact fun A ha c h => (by norm_num : (5/6 : ℝ) ≤ 11/12).trans
      ((fine n hx c A (allowed_bounded ha)).2.2.2 h)

#print axioms finite_hard
end
end Paper01.GapInterFinite
