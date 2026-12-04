import FrontUpperSetup
import FrontGridExecution
import FrontUpperBridge

/-! The two-scale threshold algorithm in the original private-coin model.
Rule and decoder are fixed before the bounded rational board is quantified.
The same run returns both a value and a pair of certified full-gap strategies. -/
namespace Paper01.FrontUpperMain
open BinaryReduction WholeWindow Upper Upper.IntervalSolver FrontUpperSetup FrontUpperParameters
open MeasureTheory ValueQueryModel
noncomputable section

private def board {n : ℕ} (A : MatrixInput n) : FrontTwoBatch.Board n := fun p => A p.1 p.2

theorem execution (n : ℕ) [NeZero n] (a s : ℝ) (ha : 0<a) (ha2 : a≤1/2) (hs : 0<s) :
    let P := params n a s ha hs
    let M := FrontGridRate.intervals s
    let T := steps a s
    let ask := FrontGridExecution.rule (n:=n) P (l n a s) M T
    let out := FrontGridExecution.out (n:=n) P (l n a s) M T
    ∀ A : MatrixInput n, Allowed .rational A →
      let tr := observe ask (FrontGridRate.rounds a s) A
      let r := fun z => out z (tr z)
      Measurable (fun z => Adaptive.queryCount (tr z)) ∧
        (∀ z, (tr z).length = FrontGridRate.rounds a s ∧ Adaptive.queryCount (tr z) ≤ paid n a s) ∧
        (∀ p : State (Fin n) (Fin n) → Prop, MeasurableSet {z | p (r z)}) ∧
        (2/3:ℝ) ≤ (law a s).real {z | FrontUpperBridge.GapOK A s (r z) ∧
            FrontUpperBridge.ValueOK A s (r z)} := by
  intro P M T ask out A hA
  have bound (i j : Fin n) : FrontHistLocal.mat (board A) i j ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨lo,hi⟩ := allowed_bounded hA i j
    change (0:ℝ) ≤ (A i j:ℝ) ∧ (A i j:ℝ) ≤ 1
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
  have alloc : (M+1:ℝ)*((T:ℝ)*(6*xi a s)) ≤ 1/3 := by
    have h := failure_le a s
    simp only [gridSize,Nat.cast_add,Nat.cast_one] at h
    dsimp only [M,T]
    linarith only [h]
  exact FrontGridExecution.actual P M (board A) bound a s (xi a s) (FrontGridRate.intervals_pos hs)
    (FrontGridRate.precision hs) ha ha2 (show 0<s/4 by positivity) rfl rfl
    (xi_pos a s) (xi_lt_one a s) rfl rfl rfl alloc

theorem algorithm (t : Task) (n : ℕ) [NeZero n] (a s : ℝ)
    (ha : 0<a) (ha2 : a≤1/2) (hs : 0<s) :
    HasAlgorithm (n:=n) (law a s) .rational t s (FrontGridRate.rounds a s) (paid n a s) := by
  let P := params n a s ha hs
  let M := FrontGridRate.intervals s
  let T := steps a s
  have h := execution n a s ha ha2 hs
  exact FrontUpperBridge.algorithm t (law a s) (FrontGridExecution.rule P (l n a s) M T)
    (FrontGridExecution.out P (l n a s) M T) s (FrontGridRate.rounds a s) (paid n a s)
    (fun A ha => (h A ha).1) (fun A ha z => ((h A ha).2.1 z).2)
    (fun A ha => (h A ha).2.2.1) (fun A ha => (h A ha).2.2.2)

/-- Every fixed precision and surplus exponent in this interval admit a
common batch cap across all positive dimensions, on all rational boards. -/
theorem feasible (t : Task) (a s : ℝ) (ha : 0<a) (ha2 : a≤1/2) (hs : 0<s) :
    FrontRates.Feasible.{0} t a s (FrontGridRate.rounds a s) :=
  of_algorithm t a s ha.le (by linarith) hs (fun n _ => algorithm t n a s ha ha2 hs)

theorem critical (t : Task) (k : ℕ) (hk : 2≤k) :
    ∃ R : ℕ, FrontRates.Feasible.{0} t (1/(k:ℝ)) (1/(k:ℝ)^2) R ∧
      (R:ℝ) ≤ 774*((k:ℝ)*Real.sqrt k) := by
  have hk2 : 2≤(k:ℝ) := by exact_mod_cast hk
  have hk0 : 0<(k:ℝ) := by linarith
  exact ⟨_,feasible t _ _ (by positivity) ((div_le_iff₀ hk0).mpr (by linarith))
      (by positivity), FrontGridRate.critical_rounds k (by omega)⟩

#print axioms execution
#print axioms feasible
#print axioms critical
end
end Paper01.FrontUpperMain
