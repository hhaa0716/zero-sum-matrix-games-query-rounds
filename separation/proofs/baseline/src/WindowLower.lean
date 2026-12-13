import FirstReadNormalForm
import FrontFeasible
import TightWholeWindow
import DepthOne

/-! Unrestricted fixed positive depth, including depth one.
The two private counting arguments of the earlier development are reproduced
in the generated file DepthOne.lean from the indicated frozen sources.
The archived public API unnecessarily required depth at least two. -/


namespace Unified
open Paper01 BinaryReduction MeasureTheory WholeWindow Filter FirstReadNormalForm
open NearExpectedRates
noncomputable section

/-- Each dimension admits its own private probability space. Charge each
cell once. Success refers to the actual decoded output, not its mean. -/
def Solves (D : InputClass) (t : WholeWindow.Task) (s : ℝ) (R : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], ∃ (Ω : Type) (space : MeasurableSpace Ω),
    let := space
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      FirstReadAlgorithm (n := n) μ D t s R (q n)

def Feasible (D : InputClass) (t : WholeWindow.Task) (a s : ℝ) (R : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, FrontBudget.ExponentBudget a q ∧ Solves D t s R q

def SingleLog (D : InputClass) (t : WholeWindow.Task) (s : ℝ) (R : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, TightWholeWindow.SingleLogBudget q ∧ Solves D t s R q

theorem original {D : InputClass} {t : WholeWindow.Task} {s : ℝ} {R : ℕ} {q : ℕ → ℝ}
    (run : Solves D t s R q) : ScannerWholeBridge.AtBudget D t s R q := by
  classical
  have h (n : ℕ) : ∃ (Ω : Type) (space : MeasurableSpace Ω),
      let := space
      ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
        ∀ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
        HasAlgorithm (n:=n) μ D t s R (q n) := by
    by_cases hn : 0 < n
    · let : NeZero n := ⟨hn.ne'⟩
      obtain ⟨Ω,m,μ,p,H⟩ := run n
      let := m
      exact ⟨Ω,m,μ,p, fun _ => firstRead_to_original μ H⟩
    · let : MeasurableSpace Unit := ⊤
      exact ⟨Unit,⊤,Measure.dirac (),inferInstance,fun e => (hn e).elim⟩
  choose Ω m μ p works using h
  exact ⟨Ω,m,μ,p,works⟩

/-- Explicit fixed-depth converse. No integrability assumptions on the
two marginal win events are introduced in the joint case. -/
theorem depth_cost {r : ℕ} (hr : 0 < r) {s : ℝ} (sep : (r:ℝ)*s < 1)
    {D : InputClass} {t : WholeWindow.Task} {R : ℕ} (hb : R ≤ 2*r-1)
    {q : ℕ → ℝ} (run : Solves D t s R q) :
    ∀ᶠ n : ℕ in atTop, (1/(1152*(r:ℝ)))*(n:ℝ)^(1+1/(r:ℝ)) ≤ q n := by
  obtain ⟨Ω,m,μ,p,valid⟩ := original run
  let := m
  let := p
  have binary := WholeWindow.restrict_binary valid
  obtain ⟨N,hN⟩ := eventually_dimension hr (sub_pos.mpr sep)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  let : NeZero n := ⟨by omega⟩
  have hdim := hN n hn
  have alg := binary n hn1
  cases t with
  | both => exact BinaryReduction.WholeJointLower.unified_cost_lower sep hdim hb (μ n) alg
  | gap =>
    have ident : NearModel.factor .gap * s = s := by simp [NearModel.factor]
    have h := Paper01.NearExpectedModel.unified_comparison (ε:=s) (q:=q n) .gap
      (by rw [ident]; exact sep) (by rw [ident]; exact hdim) hb (μ n) alg
    exact conclude hdim h.1 h.2
  | value =>
    have ident : NearModel.factor .value * (s/2) = s := by simp only [NearModel.factor]; ring
    have h := Paper01.NearExpectedModel.unified_comparison (ε:=s/2) (q:=q n) .value
      (by rw [ident]; exact sep) (by rw [ident]; exact hdim) hb (μ n) alg
    exact conclude hdim h.1 h.2

theorem small {a b c : ℝ} (hab : a < b) (hc : 0 < c) {q : ℕ → ℝ}
    (budget : FrontBudget.ExponentBudget a q) :
    ∀ᶠ n : ℕ in atTop, q n < c*(n:ℝ)^(1+b) := by
  let d := (b-a)/2
  have hd : 0 < d := by unfold d; linarith
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [budget d hd, hlim.eventually (eventually_gt_atTop (1/c)),
    eventually_ge_atTop 1] with n hn hbig hn1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  apply lt_of_le_of_lt hn
  have extra := (div_lt_iff₀ hc).mp hbig
  calc
    _ < (n:ℝ)^(1+a+d)*((n:ℝ)^d*c) := by
      simpa using mul_lt_mul_of_pos_left extra (Real.rpow_pos_of_pos hn0 (1+a+d))
    _ = c * ((n:ℝ)^(1+a+d)*(n:ℝ)^d) := by ring
    _ = _ := by rw [← Real.rpow_add hn0,show 1+a+d+d = 1+b by unfold d;ring]

def depth (s : ℝ) : ℕ := ⌈1/s⌉₊ - 1

theorem ceil_data {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < depth s ∧ (depth s:ℝ)*s < 1 ∧ depth s + 1 = ⌈1/s⌉₊ := by
  have h1 : (1:ℝ) < 1/s := (lt_div_iff₀ hs).mpr (by linarith)
  have h2 : 1 < ⌈1/s⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
  have h3 : depth s < ⌈1/s⌉₊ := by unfold depth; omega
  exact ⟨by unfold depth; omega, (lt_div_iff₀ hs).mp (Nat.lt_ceil.mp h3),by unfold depth; omega⟩

theorem lower {D : InputClass} {t : WholeWindow.Task} {s a : ℝ} {R : ℕ}
    (hs : 0 < s) (hs1 : s < 1) (ha : a < 1/(depth s:ℝ)) (run : Feasible D t a s R) :
    2 * depth s ≤ R := by
  obtain ⟨hr,hsep,_⟩ := ceil_data hs hs1
  obtain ⟨q,budget,works⟩ := run
  by_contra! bad
  have fail := depth_cost hr hsep (R:=R) (by omega) works
  obtain ⟨_,h1,h2⟩ := (fail.and (small ha
    (by positivity : (0:ℝ)<1/(1152*(depth s:ℝ))) budget)).exists
  exact (not_lt_of_ge h1) h2

#print axioms depth_cost
#print axioms lower
end
end Unified

