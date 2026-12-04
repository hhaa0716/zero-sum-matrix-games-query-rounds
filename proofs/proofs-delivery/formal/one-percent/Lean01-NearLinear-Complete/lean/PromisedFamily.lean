import PathCollision
import PathValueBridge

/-! The random hard inputs are [0,1] rational matrices of degree at most
two on the *full* n-by-n labeled board. Their exact values are also the
targets used in the statistical decision problem. -/

namespace Paper01.PathCollision
open HiddenPath HiddenPathRelabel Paper01.Path

theorem world_reps {m n : ℕ} (hn : m+3 ≤ n) (w : World n) :
    ∃ (rr : Row m ↪ Fin n) (cc : Col m ↪ Fin n),
      labelsOf rr cc = labels (k := m+1) (by omega) w := by
  let L := labels (k := m+1) (by omega : m+1+1 ≤ n) w
  refine exists_reps_of_placements L ?_ ?_ (w.1 ⟨m+2, by omega⟩) (w.2 ⟨m+1, by omega⟩) ?_ ?_
  · intro i j eq; exact Fin.ext (congrArg (@Fin.val n) (w.1.injective eq))
  · intro i j eq; exact Fin.ext (congrArg (@Fin.val n) (w.2.injective eq))
  · intro i he
    have ee := congrArg Fin.val (w.1.injective he)
    change i.val = m+2 at ee
    have hi := i.isLt
    omega
  · intro j he
    have ee := congrArg Fin.val (w.2.injective he)
    change j.val = m+1 at ee
    have hj := j.isLt
    omega

theorem path_family_facts {k n : ℕ} (hk : 0 < k) (hn : 2*k+1 < n)
    (w : World n) (b : Bool) :
    (∀ i j, oracle (labels (k := k) (by omega) w) b (i,j) ∈ Set.Icc (0:ℚ) 1) ∧
    RowBaselineDegreeTwo (fun i j => oracle (labels (k := k) (by omega) w) b (i,j)) ∧
    HasValue (fun i j => oracle (labels (k := k) (by omega) w) b (i,j))
      (1/2 + (if b then 1 / (2 * (k:ℚ) * ((k:ℚ)+1)) else 0)) := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨rr, cc, eq⟩ := world_reps (m := m) (by omega : m+3 ≤ n) w
    rw [← eq]
    refine ⟨?_, oracle_degree_two b rr cc, ?_⟩
    · intro i j; rw [oracle_eq_labeled]; exact matrix_mem_unit b m _ _
    · obtain ⟨hoff, hon, hg⟩ := oracle_exact_gap rr cc
      cases b
      · simpa using hoff
      · have he : (1 + step m) / 2 = 1/2 + 1/(2 * ((m+1:ℕ):ℚ) * (((m+1:ℕ):ℚ)+1)) := by
          unfold lengthQ at hg
          push_cast
          linarith
        exact he ▸ hon

theorem hard_bit_value {k n : ℕ} (hk : 0 < k) (hn : 2*k+1 < n)
    (w : World n) (b : Bool) :
    HasValue (fun i j => oracle (labels (k := k) (by omega) w) b (i,j))
      (1/2 + (if b then 1 / (2 * (k:ℚ) * ((k:ℚ)+1)) else 0)) :=
  (path_family_facts hk hn w b).2.2

#print axioms path_family_facts
end Paper01.PathCollision
