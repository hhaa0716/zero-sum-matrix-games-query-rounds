import C5Stop

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open BinaryReduction
def pack {n : ℕ} (t : WholeWindow.Task) (b : State (Fin n) (Fin n)) : Output t n :=
  match t with
  | .value => Paper01.Upper.IntervalSolver.midpoint b
  | .gap => (lowerModelStrategy b.row,lowerModelStrategy b.col)
  | .both => (Paper01.Upper.IntervalSolver.midpoint b,lowerModelStrategy b.row,lowerModelStrategy b.col)

theorem packGood (t : WholeWindow.Task) (A : MatrixInput n) (b : State (Fin n) (Fin n))
    (h : fullGap (fun i j => (A i j:ℝ)) b.row b.col ≤ s ∧
      |Paper01.Upper.IntervalSolver.midpoint b - gameValue (fun i j => (A i j:ℝ))| ≤ s/2) :
    Good A s t (pack t b) := by
  cases t with
  | value => exact h.2
  | gap => exact h.1
  | both => exact ⟨h.2,h.1⟩

def exactState (A : Raw n) : State (Fin n) (Fin n) :=
  let g := Batch2.restricted (fun j i => read A i j)
  ⟨g.w,g.w,g.p,g.q⟩

theorem complete (D : InputClass) (t : WholeWindow.Task) (hs : 0<s) :
    Limited n D t s 1 ((n:ℝ)^2) := by
  let pl := fun (_ : Raw n) (_ : ℕ) => (Finset.univ : Finset (Cell n)).toList
  have c : Causal (fun _ => True) pl exactState 1 := by
    constructor
    · intros;rfl
    · intro A B _ _ h
      exact congrArg exactState (funext fun i => h 0 (by omega) i (by simp [pl]))
  let C := cached pl
  let query := queryRule (fun _ => True) C
  let output := readOutput (exactState (fun _ => 0)) (fun _ => True) C exactState 1
  let m : MeasurableSpace Unit := ⊤
  let sg : MeasurableSingletonClass Unit := ⟨fun _ => trivial⟩
  refine ⟨Unit,inferInstance,m,Measure.dirac (),inferInstance,sg,fun _ => query,
    fun _ tr => pack t (output tr),?_⟩
  intro A hA
  let B : Raw n := fun p => A p.1 p.2
  let tr := run query (fun _ => B) 1
  constructor
  · intro w
    have a : (addresses tr).card = queryCount tr := Unified.distinct c B trivial
    refine ⟨a,?_⟩
    change (queryCount tr:ℝ) ≤ _
    rw [← a]
    exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans_eq (by simp [Cell,pow_two])
  have y : output tr = exactState B := compiled_output (cached_causal c) B trivial _
  let g := Batch2.restricted (fun j i => read B i j)
  have a : sound (read B) (exactState B) := ⟨g.low,g.high⟩
  have b : width (exactState B) ≤ s := by simp [exactState,width,hs.le]
  have win : Good A s t (pack t (output tr)) := by
    rw [y]
    exact packGood _ _ _ (output_guarantee a b)
  change 2/3 ≤ (Measure.dirac ()).real { _w : Unit | Good A s t (pack t (output tr)) }
  simp [win]
  norm_num

abbrev Family := ℕ → InputClass → WholeWindow.Task → ℝ → ℝ → Prop
def Between (P : Family) : Prop :=
  ∀ n [NeZero n] D t s q,
    ((∃ R, Limited n D t s R q) → P n D t s q) ∧ (P n D t s q → Admissible n D t s q)

def unrestricted : Family := fun n D t s q => ∃ _ : NeZero n, Admissible n D t s q

theorem standard : Between unrestricted := by
  intro n nz D t s q
  exact ⟨fun ⟨_,alg⟩ => ⟨nz,allow alg⟩,fun ⟨_,alg⟩ => alg⟩

def optimum (P : Family) (n : ℕ) (D : InputClass) (t : WholeWindow.Task) (s : ℝ) :=
  sInf {q : ℝ | P n D t s q}

theorem opt_lower {P : Family} (h : Between P) (hs : 0<s)
    (bound : ∀ q, Admissible n D t s q → Q ≤ q) : Q ≤ optimum P n D t s := by
  apply le_csInf
  · exact ⟨_,(h n D t s _).1 ⟨1,complete D t hs⟩⟩
  · exact fun q hq => bound q ((h n D t s q).2 hq)

theorem opt_upper {P : Family} (h : Between P)
    (low : ∃ b, ∀ q, Admissible n D t s q → b ≤ q)
    {R : ℕ} (f : Limited n D t s R Q) : optimum P n D t s ≤ Q := by
  obtain ⟨b,hb⟩ := low
  exact csInf_le ⟨b,fun q hq => hb q ((h n D t s q).2 hq)⟩ ((h n D t s Q).1 ⟨R,f⟩)

#print axioms complete
#print axioms standard
#print axioms opt_lower
#print axioms opt_upper
end
end Complexity

