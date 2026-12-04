import ScannerWholeBridge
import PairWholeWindow
import WindowLimit
import NearPolylog

/-! Least dimension-independent batch caps with worst-input expected cost
`O_s(n log(2n))`. The coefficient may depend on the fixed precision. Each
input class and each of the three output requirements has its own optimum. -/
namespace BinaryReduction.TightWholeWindow

open Paper01 Filter
open scoped Topology
open WholeWindow (InputClass Task)
open ScannerWholeBridge (AtBudget)
noncomputable section

/-- The fixed-precision query budget is eventually at most one constant
times `n log(2n)`. The algorithms themselves run in every positive dimension. -/
def SingleLogBudget (q : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, q n ≤ C*n*Real.log (2*(n:ℝ))

def Admissible (D : InputClass) (t : Task) (s : ℝ) (R : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, SingleLogBudget q ∧ AtBudget D t s R q

theorem nearlinear {q : ℕ → ℝ} (h : SingleLogBudget q) : NearModel.NearLinear q := by
  obtain ⟨C, hC, bound⟩ := h
  exact NearPolylog.polylog_nearlinear q 1 hC (by simpa only [pow_one] using bound)

theorem to_admissible {D : InputClass} {t : Task} {s : ℝ} {R : ℕ}
    (h : Admissible D t s R) : WholeWindow.Admissible D t s R := by
  obtain ⟨q, budget, run⟩ := h
  exact run.to_admissible (nearlinear budget)

theorem upper (D : InputClass) (t : Task) (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    Admissible D t s (2*⌈1/s⌉₊+3) := by
  refine ⟨_, ⟨426240/s^4, by positivity, ?_⟩, ScannerWholeBridge.window D t s hs hs1⟩
  exact Eventually.of_forall fun n => le_of_eq (by ring)

/-- The infimum is taken again after restricting the budget. -/
def optimal (D : InputClass) (t : Task) (s : ℝ) : ℕ := sInf {R | Admissible D t s R}

theorem optimal_isLeast (D : InputClass) (t : Task) (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    IsLeast {R | Admissible D t s R} (optimal D t s) :=
  ⟨Nat.sInf_mem ⟨_, upper D t s hs hs1⟩, fun _ h => Nat.sInf_le h⟩

/-- The same five-integer difference holds for every one of the six tighter
optima, including the joint task with only its own success event measurable. -/
theorem five_batch_window (D : InputClass) (t : Task) (s : ℝ) (hs : 0<s) (hs4 : s<1/4) :
    2*⌈1/s⌉₊-2 ≤ optimal D t s ∧ optimal D t s ≤ 2*⌈1/s⌉₊+3 := by
  have hs1 : s ≤ 1 := by linarith
  have least := optimal_isLeast D t s hs hs1
  exact ⟨WholeWindow.lower D t s hs hs4 _ (to_admissible least.1), least.2 (upper D t s hs hs1)⟩

theorem optimal_coefficient_two (D : InputClass) (t : Task) :
    Tendsto (fun s : ℝ => s * (optimal D t s : ℝ)) (𝓝[>] 0) (𝓝 2) :=
  WindowLimit.coefficient_two (optimal D t) (five_batch_window D t)

theorem one_percent (D : InputClass) (t : Task) :
    201 ≤ optimal D t (1/100) ∧ optimal D t (1/100) ≤ 203 := by
  have least := optimal_isLeast D t (1/100) (by norm_num) (by norm_num)
  refine ⟨PairWholeWindow.lower D t _ (to_admissible least.1), ?_⟩
  convert (five_batch_window D t (1/100) (by norm_num) (by norm_num)).2 using 1
  norm_num

#print axioms upper
#print axioms optimal_isLeast
#print axioms five_batch_window
#print axioms optimal_coefficient_two
#print axioms one_percent

end
end BinaryReduction.TightWholeWindow
