import RatioLaw

namespace Review.Manuscript.Direct
open Batch2 PaperOnline BinaryReduction.FrontTwoBatch Complexity
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096
variable {n J T : ℕ} [NeZero n] [NeZero T]

omit [NeZero n] in
theorem unit_box (hJ : 0 < J) (A : Grid n J) (i j : Fin n) :
    realGame (board A) i j ∈ Set.Icc (0:ℝ) 1 := by
  have ha : board A (i,j) ∈ Set.Icc (0:ℚ) 1 := by
    unfold board
    constructor
    · positivity
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_of_lt_succ (A (i,j)).isLt
  change ((board A (i,j) : ℚ) : ℝ) ∈ Set.Icc (0:ℝ) 1
  exact ⟨by exact_mod_cast ha.1,by exact_mod_cast ha.2⟩

theorem lists_ok {s : ℝ} (hs : 0 < s) (hu : s < 1)
    (he : T = duration n s) (ht : T < n) :
    ∃ J : ℕ, 0 < J ∧ ∃ p : Policy (Fin n) T,
      ∀ A : Board n, (∀ i, A i ∈ Set.Icc (0:ℚ) 1) →
      3/4 ≤ E (mass (J:=J) p) (fun w => pass (realGame A) s
        (cert (realGame (board (grid J A))) (row w A) (col w A))) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (4/s)
  have pj : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  have jn : 0 < J := by exact_mod_cast pj
  have hj : 2 * (1/(J:ℝ)) ≤ s/2 := by
    have v : 1/(J:ℝ) ≤ s/4 :=
      (div_le_iff₀ pj).mpr (by linarith [(div_lt_iff₀ hs).mp hJ])
    linarith
  obtain ⟨p,hp⟩ := direct_success hs hu he ht
  refine ⟨J,jn,p,?_⟩
  intro A ha
  let a := grid J A
  exact hp (realGame (board a)) (unit_box jn a) (mass p) (mass_ok p)
    (rr a) (cc a) (draw_law p a) (realGame A) (1/J) (approx jn ha) hj

#print axioms lists_ok
end
end Review.Manuscript.Direct