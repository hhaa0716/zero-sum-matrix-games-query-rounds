import SearchWitness
import PathValueBridge
import PathCollision

/-! The ordinary-Nash mass test on the same full-matrix oracle and random
permutation placements used for the information-theoretic argument. -/

namespace Paper01.PathCollision

open HiddenPath HiddenPath.Search Paper01.Path

theorem search_terminal_mass (m n : ℕ) (h : m+3 ≤ n) (w : World n)
    (x y : Mixed (Fin n)) (s : ℝ)
    (hn : OrdinaryNash
      (fun i j => (oracle (labels (k := m+1) (by omega) w) true (i,j) : ℝ)) x y s) :
    2 * ((m:ℝ)+1) * (1 / (2*((m:ℝ)+1)*((m:ℝ)+2)) - 2*s) ≤
      x.weight (w.1 ⟨m+1, by omega⟩) := by
  let L := labels (k := m+1) (by omega) w
  let ro := w.1 ⟨m+2, by omega⟩
  let co := w.2 ⟨m+1, by omega⟩
  have hr : Function.Injective L.row := by
    intro i j eq
    exact Fin.ext (congrArg (@Fin.val n) (w.1.injective eq))
  have hc : Function.Injective L.col := by
    intro i j eq
    exact Fin.ext (congrArg (@Fin.val n) (w.2.injective eq))
  have hro (i) : L.row i ≠ ro := by
    intro eq
    have no := congrArg Fin.val (w.1.injective eq)
    have ilt := i.isLt
    change i.val = m+2 at no
    omega
  have hco (j) : L.col j ≠ co := by
    intro eq
    have no := congrArg Fin.val (w.2.injective eq)
    have jlt := j.isLt
    change j.val = m+1 at no
    omega
  obtain ⟨rr, cc, eql⟩ := exists_reps_of_placements L hr hc ro co hro hco
  have hn' : OrdinaryNash
      (fun i j => (HiddenPathRelabel.labeledMatrix true rr cc i j : ℝ)) x y s := by
    simpa only [← oracle_eq_labeled, eql] using hn
  have he : rr last = w.1 ⟨m+1, by omega⟩ := by
    have t := congrArg (fun z : Labels (m+1) (Fin n) (Fin n) => z.row (Fin.last (m+1))) eql
    change rr (rowAt (Fin.last (m+1))) = w.1 (Fin.castLE _ (Fin.last (m+1))) at t
    rw [rowAt_last] at t
    refine t.trans (congrArg w.1 (Fin.ext ?_))
    simp
  have bound := labeled_terminal_mass rr cc x y s hn'
  rw [he] at bound
  convert bound using 1
  push_cast [lengthQ]
  ring

end Paper01.PathCollision
