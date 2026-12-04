import CrossTrimmed
import CrossRun

/-! Compute the trimmed strategies and the value estimate from the local
phase reports alone. The ideal trajectory has the claimed accuracy for
every initial sample, including samples on which the cost cap is exceeded. -/
namespace BinaryReduction.CrossTrimmedRun

open Finset Paper01.Upper.IntervalSolver Paper01.Upper.ZeroError
open BinaryReduction.CrossHistory BinaryReduction.CrossRun
noncomputable section

structure Report (n : ℕ) where
  row : Mix (Fin n)
  col : Mix (Fin n)
  value : ℝ

private def top {N : ℕ} (w : Fin (N+1) → ℝ) : Fin (N+1) :=
  (univ.exists_max_image w univ_nonempty).choose

private def bottom {N : ℕ} (w : Fin (N+1) → ℝ) : Fin (N+1) :=
  (univ.exists_min_image w univ_nonempty).choose

/-- Ties between phase values are broken by the same choice on every
occurrence of the same phase data. The numerical report is the midpoint of
the two certified endpoints. -/
def report {n N : ℕ} (hN : 0 < N) (δ : ℝ)
    (p : Fin (N+1) → Phase (Fin n) (Fin n)) : Report n :=
  let w := fun t => (p t).w
  let hi := top w
  let lo := bottom w
  let S := ∑ t, w t
  let L := (S - w lo - w hi) / N - δ
  let U := (S - w hi + 1 - w lo) / N + δ
  ⟨CrossTrimmed.mixExcept hN (fun t => (p t).x) lo,
   CrossTrimmed.mixExcept hN (fun t => (p t).y) hi, (L+U)/2⟩

private theorem except_one {α : Type*} [Nonempty α] (P : α → Prop)
    (uniq : ∀ t u, ¬ P t → ¬ P u → t=u) : ∃ b, ∀ t, t ≠ b → P t := by
  classical
  by_cases h : ∃ t, ¬ P t
  · obtain ⟨b, hb⟩ := h
    exact ⟨b, fun t hne => by_contra (fun ht => hne (uniq t b ht hb))⟩
  · exact ⟨Classical.arbitrary α, fun t _ => by_contra (fun hn => h ⟨t, hn⟩)⟩

/-- Soundness of the trimmed reports on the actual ideal phases. All
original payoff entries lie in [0,1]. Both seed sets are nonempty. -/
theorem ideal_report_sound {n m N : ℕ} [NeZero n] [NeZero m]
    (A : Board n) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) (hN : 0 < N) (r c : Fin m → Fin n) :
    let ps := fun t : Fin (N+1) => phaseAt A δ (seed r c) (select A hA hδ) t
    let out := report hN δ ps
    fullGap A out.row out.col ≤ 1/(N:ℝ)+2*δ ∧
      |out.value-gameValue A| ≤ (1/(N:ℝ)+2*δ)/2 := by
  classical
  let S := seed r c
  let F := select A hA hδ
  let R := ideal A δ S F
  let p := phaseAt A δ S F
  have val (t : ℕ) : valid A (R t) (pick A hA hδ (R t)) := by
    have hr : r 0 ∈ (R t).rows :=
      rows_mono A δ S F (Nat.zero_le t) (mem_image_of_mem r (mem_univ 0))
    have hc : c 0 ∈ (R t).cols :=
      cols_mono A δ S F (Nat.zero_le t) (mem_image_of_mem c (mem_univ 0))
    rw [pick, dif_pos (show (R t).rows.Nonempty ∧ (R t).cols.Nonempty from
      ⟨⟨_, hr⟩, ⟨_, hc⟩⟩)]
    exact Subtype.property _
  have safe (t : ℕ) : locallySafe A δ (R t) (p t) := by
    simpa [locallySafe, p, R, F, phaseAt, select, empirical_mean] using (val t).2
  obtain ⟨rowUniq, colUniq⟩ := no_second_violation (T:=N+1) A δ S F (fun t _ => safe t)
  let w := fun t : Fin (N+1) => (p t).w
  have hhi (t) : w t ≤ w (top w) :=
    (univ.exists_max_image w univ_nonempty).choose_spec.2 t (mem_univ t)
  have hlo (t) : w (bottom w) ≤ w t :=
    (univ.exists_min_image w univ_nonempty).choose_spec.2 t (mem_univ t)
  apply CrossTrimmed.game_trimmed hN A hA (fun t => (p t).x) (fun t => (p t).y)
    w (top w) (bottom w) (fun t => (val t).1) hhi hlo hδ.le
  · intro i
    apply except_one
    intro t u ht hu
    exact rowUniq i t u (lt_of_not_ge ht) (lt_of_not_ge hu)
  · intro j
    apply except_one
    intro t u ht hu
    exact colUniq j t u (lt_of_not_ge ht) (lt_of_not_ge hu)

theorem ideal_report_target {n m : ℕ} [NeZero n] [NeZero m]
    (A : Board n) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    {s : ℝ} (hs : 0 < s) (r c : Fin m → Fin n) :
    let N := ⌈1/s⌉₊+1
    let δ : ℝ := s^2/(2*(1+s))
    let hδ : 0 < δ := by dsimp [δ]; positivity
    let ps := fun t : Fin (N+1) => phaseAt A δ (seed r c) (select A hA hδ) t
    let out := report (Nat.zero_lt_succ _) δ ps
    fullGap A out.row out.col ≤ s ∧ |out.value-gameValue A| ≤ s/2 := by
  let hδ : 0 < s^2/(2*(1+s)) := by positivity
  obtain ⟨hgap,hval⟩ := ideal_report_sound A hA hδ (Nat.zero_lt_succ ⌈1/s⌉₊) r c
  exact ⟨hgap.trans (CrossTrimmed.target_width hs),
    hval.trans (by linarith [CrossTrimmed.target_width hs])⟩

#print axioms ideal_report_sound
#print axioms ideal_report_target
end
end BinaryReduction.CrossTrimmedRun
