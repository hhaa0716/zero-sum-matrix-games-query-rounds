import ExtensionCheck.RectDual
import AdaptiveTranscript
import GapEndSymmetry

/-! Appendix K orientation change, using the paper's actual finite-game value, full
gap, history-only query rule and rational observations. -/
namespace Paper01.ExtensionCheck.RectOriginal
open Upper.IntervalSolver
open RectDual (reverse pullRule decode)
noncomputable section

variable {I J : Type*}
section Geometry
variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem game_value (A : I → J → ℝ) : gameValue (reverse A) = 1 - gameValue A :=
  GapEndSymmetry.value_dual A

theorem full_gap (A : I → J → ℝ) (x : Mix I) (y : Mix J) :
    fullGap (reverse A) y x = fullGap A x y := RectDual.gap_reverse A x y

/-- The two requested predicates hold on exactly the same tapes, after decoding
the numerical answer and interchanging the strategies. -/
theorem correct_iff (A : I → J → ℝ) (x : Mix I) (y : Mix J) (v s : ℝ) :
    (|v - gameValue (reverse A)| ≤ s/2 ∧ fullGap (reverse A) y x ≤ s) ↔
    (|(1-v) - gameValue A| ≤ s/2 ∧ fullGap A x y ≤ s) := by
  rw [game_value, full_gap, show v - (1 - gameValue A) = -((1-v) - gameValue A) by ring, abs_neg]

end Geometry

private theorem run_eq {K V : Type*} (ask : Adaptive.Rule K V) (a : K → V) (t : ℕ) :
    Adaptive.run ask (fun _ => a) t = RectDual.run ask a t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Adaptive.run, RectDual.run, ih]

theorem transcript (A : I → J → ℚ) (ask : Adaptive.Rule (J × I) ℚ) (t : ℕ) :
    decode (Adaptive.run (pullRule ask) (fun _ => Function.uncurry A) t) =
      Adaptive.run ask (fun _ => Function.uncurry (reverse A)) t := by
  rw [run_eq, run_eq, RectDual.run_decode]

private theorem count_decode (h : Adaptive.Transcript (I × J) ℚ) :
    Adaptive.queryCount (decode h) = Adaptive.queryCount h := by
  induction h with
  | nil => rfl
  | cons batch h ih =>
    change (batch.map _).length + Adaptive.queryCount (decode h) =
      batch.length + Adaptive.queryCount h
    rw [List.length_map, ih]

theorem entry_cost (A : I → J → ℚ) (ask : Adaptive.Rule (J × I) ℚ) (t : ℕ) :
    Adaptive.queryCount (Adaptive.run (pullRule ask) (fun _ => Function.uncurry A) t) =
      Adaptive.queryCount (Adaptive.run ask (fun _ => Function.uncurry (reverse A)) t) := by
  rw [← transcript, count_decode]

theorem cached_cost [DecidableEq I] [DecidableEq J]
    (A : I → J → ℚ) (ask : Adaptive.Rule (J × I) ℚ) (t : ℕ) :
    RectDual.paid (Adaptive.run (pullRule ask) (fun _ => Function.uncurry A) t) =
      RectDual.paid (Adaptive.run ask (fun _ => Function.uncurry (reverse A)) t) := by
  rw [← transcript, RectDual.paid_decode]

section Reports
variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {Ω : Type*}

structure Report (K L : Type*) [Fintype K] [Fintype L] where
  estimate : ℝ
  row : Mix K
  col : Mix L

def good (A : I → J → ℚ) (s : ℝ) (r : Report I J) :=
  |r.estimate - gameValue (fun i j => (A i j : ℝ))| ≤ s/2 ∧
  fullGap (fun i j => (A i j : ℝ)) r.row r.col ≤ s

def flipReport (r : Report J I) : Report I J := ⟨1 - r.estimate, r.col, r.row⟩

/-- For every private-tape space, every query rule and every decoder, the
two joint-success events coincide as sets. Hence they have identical probability
under any law on the tapes. The rule examines only past physical replies. -/
theorem joint_event (A : I → J → ℚ) (s : ℝ) (t : ℕ)
    (ask : Ω → Adaptive.Rule (J × I) ℚ)
    (out : Ω → Adaptive.Transcript (J × I) ℚ → Report J I) :
    {w | good A s (flipReport (out w (decode (Adaptive.run (pullRule (ask w))
          (fun _ => Function.uncurry A) t))))} =
    {w | good (reverse A) s (out w (Adaptive.run (ask w)
          (fun _ => Function.uncurry (reverse A)) t))} := by
  ext w
  simp only [Set.mem_ofPred_eq, transcript]
  let r := out w (Adaptive.run (ask w) (fun _ => Function.uncurry (reverse A)) t)
  have castrev : (fun j i => ((reverse A j i : ℚ) : ℝ)) =
      reverse (fun i j => (A i j : ℝ)) := by
    funext j i
    simp [reverse]
  unfold good
  rw [castrev]
  exact (correct_iff _ r.col r.row r.estimate s).symm

end Reports

#print axioms game_value
#print axioms full_gap
#print axioms joint_event
#print axioms entry_cost
#print axioms cached_cost

end
end Paper01.ExtensionCheck.RectOriginal
