import CausalCompiler
import SparseTerminal

/-! A single sparse threshold stage in the entry-query model of §8.
Baselines are the public data furnished by the preliminary batch. The
small-board branch reads the whole matrix once and pads with empty batches
to the same stage length. -/

namespace Paper01.Upper.SparseProtocol
open SparseRun Finset
open scoped Classical
variable {n : ℕ}

abbrev Board (n : ℕ) := Fin n × Fin n → ℚ

def residual (A : Board n) (b c : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (A (i,j) : ℝ) - (b i + c j)

noncomputable def instanceProblem (A : Board n) (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ) :=
  runProblem b c (residual A b c) v ε d

@[simp] theorem instance_entry (A : Board n) (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ)
    (ij : Fin n × Fin n) :
    (instanceProblem A b c v ε d).entry ij = (A ij : ℝ) := by
  obtain ⟨i,j⟩ := ij
  simp only [Problem.entry, Problem.aug, instanceProblem, runProblem, residual]
  ring

def Fits (n d : ℕ) (ε : ℝ) := 4*d+1 ≤ n ∧ ⌈2*(d:ℝ)/ε⌉₊ ≤ n

noncomputable def steps (ε : ℝ) := ⌈Real.sqrt (4/ε)⌉₊
noncomputable def stageLength (ε : ℝ) := 2 * steps ε + 1

noncomputable def plan (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ) (A : Board n) (t : ℕ) :
    List (Fin n × Fin n) :=
  if Fits n d ε then (instanceProblem A b c v ε d).schedule t
  else if t = 0 then rowCells univ n else []

noncomputable def answer [Nonempty (Fin n)] (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ)
    (A : Board n) := sparseStage b c (residual A b c) v ε d

/-- With the reconstructed residual satisfying the sparse promise, the reply
certifies the original rational board that answered the queries. -/
theorem answer_correct [Nonempty (Fin n)] (A : Board n) (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ)
    (hd : 0 < d) (hε : 0 < ε)
    (amp : ∀ i j, |residual A b c i j| ≤ 2)
    (rowDeg : ∀ i, (SparsePayoff.support (residual A b c i)).card ≤ d)
    (colDeg : ∀ j, (univ.filter (fun i => residual A b c i j ≠ 0)).card ≤ d) :
    correct (fun i j => (A (i,j) : ℝ)) v ε (answer b c v ε d A) := by
  have eqA : (fun i j => b i + c j + residual A b c i j) = (fun i j => (A (i,j) : ℝ)) := by
    funext i j
    unfold residual
    ring
  rw [← eqA]
  exact sparseStage_correct b c (residual A b c) v ε d hd hε amp rowDeg colDeg

private theorem statedPrior {b c : Fin n → ℝ} {v ε : ℝ} {d t : ℕ} {A B : Board n}
    (hf : Fits n d ε) (h : CausalCompiler.agree (plan b c v ε d) A B t) :
    PriorAgreement (instanceProblem A b c v ε d) (instanceProblem B b c v ε d) t := by
  intro u hu ij hj
  rw [instance_entry, instance_entry]
  exact_mod_cast h u hu ij (by simpa only [plan, if_pos hf] using hj)

/-- Both the queried batches and the strategy returned by a threshold
decision agree whenever the available rational entry answers agree. -/
theorem stageCausal [Nonempty (Fin n)] (b c : Fin n → ℝ) (v ε : ℝ) (d : ℕ) :
    CausalCompiler.Causal (fun _ => True) (plan b c v ε d) (answer b c v ε d)
      (stageLength ε) := by
  constructor
  · intro A B _ _ t _ h
    by_cases hf : Fits n d ε
    · simp only [plan, if_pos hf]
      exact schedule_eq_of_prior (p := instanceProblem A b c v ε d) (q := instanceProblem B b c v ε d)
        rfl t (statedPrior hf h)
    · simp only [plan, if_neg hf]
  · intro A B _ _ h
    by_cases hf : Fits n d ε
    · have hp := statedPrior hf h
      have hh : 4*d+1 ≤ n ∧ ⌈2*(d:ℝ)/ε⌉₊ ≤ n := hf
      simp only [answer, sparseStage, if_pos hh]
      exact test_eq_of_prior (p := instanceProblem A b c v ε d) (q := instanceProblem B b c v ε d)
        rfl (topChoice b ⌈2*(d:ℝ)/ε⌉₊).1 (steps ε) hp
    · have same : A = B := by
        funext ij
        apply h 0 (by unfold stageLength; omega)
        simp only [plan, if_neg hf, if_true]
        exact mem_rowCells.mpr (mem_univ _)
      rw [same]

#print axioms stageCausal
#print axioms answer_correct
end Paper01.Upper.SparseProtocol
