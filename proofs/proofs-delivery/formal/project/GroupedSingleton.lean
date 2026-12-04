import IntervalSolver
import AdaptiveTranscript

/-! The one-cell case used to extend the grouped algorithm to all positive
dimensions. Only one entry request is needed and its answer is the exact value. -/
namespace Paper01.Upper.GroupedSingleton
open Finset IntervalSolver Paper01.Adaptive
noncomputable section

abbrev Cell := Fin 1 × Fin 1

def strategy : Mix (Fin 1) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ _⟩

def ask : Rule Cell ℝ := fun t _ => if t=0 then [(0,0)] else []

def report (h : Transcript Cell ℝ) : ℝ :=
  match h with
  | [[(_,v)]] => v
  | _ => 0

theorem read_once (A : Fin 1 → Fin 1 → ℝ) :
    let h := run ask (fun _ ij => A ij.1 ij.2) 1
    queryCount h = 1 ∧ report h = A 0 0 := by constructor <;> rfl

theorem exact_output (A : Fin 1 → Fin 1 → ℝ) :
    fullGap A strategy strategy = 0 ∧ A 0 0 = gameValue A := by
  have H : ∀ i j, A i j = A 0 0 := fun i j => by
    rw [Subsingleton.elim i (0:Fin 1), Subsingleton.elim j (0:Fin 1)]
  have val := bounds_value (A := A) (x := strategy) (y := strategy) (l := A 0 0) (u := A 0 0)
    (by intro j; simp only [H, mean_const]; exact le_rfl)
    (by intro i; change mean strategy (fun j => A i j) ≤ _; simp only [H, mean_const]; exact le_rfl)
  refine ⟨?_, le_antisymm val.1 val.2⟩
  unfold fullGap
  have eq : A = fun _ _ => A 0 0 := funext fun i => funext (H i)
  change univ.sup' _ (fun i => mean strategy (A i)) -
    univ.inf' _ (fun j => mean strategy (fun i => A i j)) = 0
  conv_lhs => rw [eq]
  simp

theorem accurate (A : Fin 1 → Fin 1 → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    let h := run ask (fun _ ij => A ij.1 ij.2) 1
    queryCount h = 1 ∧ fullGap A strategy strategy ≤ s ∧ |report h-gameValue A| ≤ s/2 := by
  obtain ⟨goal,value⟩ := exact_output A
  obtain ⟨how,observed⟩ := read_once A
  refine ⟨how,goal.le.trans hs,?_⟩
  rw [observed,value,sub_self,abs_zero]
  positivity

#print axioms accurate
end
end Paper01.Upper.GroupedSingleton
