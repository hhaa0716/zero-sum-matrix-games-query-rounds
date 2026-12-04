import GapEndWeights
import TightMWReadout

/-! An observable certificate for the row-minimizing loss matrix, using the
paper's original row-maximizing value on its transpose. All entries are real. -/
namespace Paper01.GapEndRead
open GapEnd Finset Upper.IntervalSolver Upper.ZeroError
noncomputable section
variable {n : ℕ} [NeZero n]

def least (A : Board n) (h : Hist n) : Fin n :=
  (univ.exists_min_image (GapEnd.rowScore A h) univ_nonempty).choose
def greatest (A : Board n) (h : Hist n) : Fin n :=
  (univ.exists_max_image (GapEnd.colScore A h) univ_nonempty).choose
def trans (A : Board n) (i j : Fin n) : ℝ := A j i
def state (A : Board n) (h : Hist n) (ht : 0 < h.length) : State (Fin n) (Fin n) :=
  ⟨GapEnd.rowScore A h (least A h) / h.length,
  GapEnd.colScore A h (greatest A h) / h.length,
  TightMWReadout.colMix h ht, TightMWReadout.rowMix h ht⟩

private theorem list_sum {α : Type*} (h : List α) (f : α → ℝ) :
    (∑ k : Fin h.length, f (h.get k)) = (h.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map h f)

theorem valid (A : Board n) (h : Hist n) (ht : 0 < h.length) :
    sound (trans A) (state A h ht) := by
  have hp : 0<(h.length:ℝ) := by exact_mod_cast ht
  constructor
  · intro i
    change GapEnd.rowScore A h (least A h)/h.length ≤
      mean (TightMWReadout.colMix h ht) (fun j => A i j)
    rw [TightMWReadout.colMix,empirical_mean,SamplingNet.empirical]
    apply (div_le_div_iff_of_pos_right hp).2
    change _ ≤ ∑ k : Fin h.length,(fun v : Fin n × Fin n => A i v.2) (h.get k)
    rw [list_sum h (fun v : Fin n × Fin n => A i v.2)]
    exact (univ.exists_min_image (GapEnd.rowScore A h) univ_nonempty).choose_spec.2 i (mem_univ _)
  · intro j
    change mean (TightMWReadout.rowMix h ht) (fun i => A i j) ≤
      GapEnd.colScore A h (greatest A h)/h.length
    rw [TightMWReadout.rowMix,empirical_mean,SamplingNet.empirical]
    apply (div_le_div_iff_of_pos_right hp).2
    change (∑ k : Fin h.length,(fun v : Fin n × Fin n => A v.1 j) (h.get k)) ≤ _
    rw [list_sum h (fun v : Fin n × Fin n => A v.1 j)]
    exact (univ.exists_max_image (GapEnd.colScore A h) univ_nonempty).choose_spec.2 j (mem_univ _)

theorem lower_value (A : Board n) (h : Hist n) (ht : 0 < h.length) :
    GapEnd.rowScore A h (least A h)/h.length ≤ gameValue (trans A) :=
  (bounds_value (valid A h ht).1 (valid A h ht).2).1

theorem raw_minimum (A : Board n) (h : Hist n) :
    GapEnd.rowScore A h (least A h) ≤ (h.length:ℝ)*gameValue (trans A) := by
  by_cases he : h.length=0
  · have hh := List.length_eq_zero_iff.mp he
    simp [hh,GapEnd.rowScore]
  · have hp : 0<h.length := by omega
    have pr : 0<(h.length:ℝ) := by exact_mod_cast hp
    simpa [mul_comm] using (div_le_iff₀ pr).1 (lower_value A h hp)

theorem observable (A : Board n) (h : Hist n) (ht : 0 < h.length) {s : ℝ}
    (ok : GapEnd.colScore A h (greatest A h)/h.length -
      GapEnd.rowScore A h (least A h)/h.length ≤ s) :
    fullGap (trans A) (state A h ht).row (state A h ht).col ≤ s ∧
      |midpoint (state A h ht) - gameValue (trans A)| ≤ s/2 :=
  output_guarantee (valid A h ht) ok

#print axioms valid
#print axioms observable
end
end Paper01.GapEndRead
