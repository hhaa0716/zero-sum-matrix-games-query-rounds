import FareyPointGap
import FareyStageFinite
import FareyStageRun
import FareyStopping

/-! Run the public denominator-grid stopping test on a product of finite
stage tapes. The rule, stopping decision, and decoder depend only on the
chosen tape and the actual past answers. All query and round caps are
pathwise. For a fixed promised board, one narrow interval on any coordinate
forces an exact output, including when the run has already stopped earlier. -/
namespace Paper01.FareyGridProtocol
open Adaptive ValueQueryModel PathCollision BinaryReduction.WholeWindow
open Upper.IntervalSolver MeasureTheory FareyStageRun
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

abbrev board (A : MatrixInput n) : Cell n → ℚ := fun c => A c.1 c.2
abbrev value (A : MatrixInput n) : ℝ := gameValue (fun i j => (A i j : ℝ))

variable {w : ℝ} {r e : ℕ}

def stage (D : ℕ) (S : FareyStageFinite.Stage n w r e) (z : S.Ω) :
    FareyStageRun.Stage (Cell n) ℚ ℝ where
  rounds := r
  ask := S.ask z
  cert := fun tr => let I := S.out z tr
                    FareyStopping.decodeInterval (GapRationalReadout.BoundedFraction D) I.1 I.2

def good (S : FareyStageFinite.Stage n w r e) (A : MatrixInput n) : Set S.Ω :=
  {z | let I := S.out z (observe S.ask r A z); I.2-I.1 ≤ w}

theorem good_prob (S : FareyStageFinite.Stage n w r e) (A : MatrixInput n)
    (hA : Allowed .binary A) : 5/6 ≤ S.law.real (good S A) := S.probability A hA

theorem cert_sound (D : ℕ) (S : FareyStageFinite.Stage n w r e) (A : MatrixInput n)
    (hA : Allowed .binary A) (hv : GapRationalReadout.BoundedFraction D (value A))
    (z : S.Ω) (v : ℝ) (hc : (stage D S z).cert (localRun (stage D S z) (board A)) = some v) :
    v = value A := by
  exact FareyStopping.decode_sound ⟨hv,(S.path A hA z).2⟩ hc

theorem cert_at (D : ℕ) (S : FareyStageFinite.Stage n w r e) (A : MatrixInput n)
    (hA : Allowed .binary A) {q : ℕ} {a : ℤ} (hq : 0<q) (hqD : q≤D)
    (vrep : value A * (q:ℝ) = a) (hw : w < 1/((q:ℝ)*D)) (z : S.Ω)
    (hz : z ∈ good S A) :
    (stage D S z).cert (localRun (stage D S z) (board A)) = some (value A) := by
  exact FareyStopping.decode_of_width ⟨⟨a,q,hq,hqD,vrep⟩,(S.path A hA z).2⟩
    (fun _ ht neq => FareyPointGap.point_gap hq vrep ht neq) (lt_of_le_of_lt hz hw)

variable {k : ℕ} {s : Fin k → ℝ} {R Q : Fin k → ℕ}

abbrev Tape (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i)) :=
  (i : Fin k) → (S i).Ω

def program (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (z : Tape S) : List (FareyStageRun.Stage (Cell n) ℚ ℝ) :=
  List.ofFn (fun i => stage D (S i) (z i))

abbrev ask (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (z : Tape S) := chain (program D S z)
abbrev halt (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (z : Tape S) := shouldStop (program D S z)
def out (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (z : Tape S) (tr : Transcript (Cell n) ℚ) : ℝ :=
  (output (program D S z) tr).getD 0
abbrev batches (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (A : MatrixInput n) (z : Tape S) := wait (board A) (program D S z)

theorem halt_iff (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (A : MatrixInput n) (z : Tape S) (t : ℕ) :
    halt D S z (observe (ask D S) t A z) = true ↔ batches D S A z ≤ t :=
  observed_stopping_time _ _ _

theorem batches_le (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (A : MatrixInput n) (z : Tape S) : batches D S A z ≤ ∑ i, R i := by
  unfold batches wait program
  rw [reached_ofFn]
  exact Finset.sum_le_sum (fun i _ => stageCharge_le _ _ _ i)

theorem paid_le (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (A : MatrixInput n) (hA : Allowed .binary A) (z : Tape S) :
    queryCount (observe (ask D S) (batches D S A z) A z) ≤ ∑ i, Q i := by
  have h := (stopped_replay (program D S z) (board A) 0).2
  change queryCount (run (chain (program D S z)) (fun _ => board A)
    (wait (board A) (program D S z))) ≤ _
  rw [Nat.add_zero] at h
  rw [h]
  unfold fee program
  rw [reached_ofFn]
  exact Finset.sum_le_sum (fun i _ => (stageCharge_le _ _ _ i).trans ((S i).path A hA (z i)).1)

private theorem correct_at (D : ℕ)
    (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (A : MatrixInput n) (hA : Allowed .binary A) {q : ℕ} {a : ℤ}
    (hq : 0<q) (hqD : q≤D) (vrep : value A * (q:ℝ) = a)
    (j : Fin k) (hw : s j < 1/((q:ℝ)*D)) (z : Tape S) (hgood : z j ∈ good (S j) A) :
    out D S z (observe (ask D S) (batches D S A z) A z) = value A := by
  let G := program D S z
  have hm : stage D (S j) (z j) ∈ G := List.mem_ofFn.mpr ⟨j,rfl⟩
  have cert := cert_at D (S j) A hA hq hqD vrep hw (z j) hgood
  have hfirst : first (board A) G ≠ none := by
    intro hn
    have := (first_none_iff G (board A)).1 hn _ hm
    rw [cert] at this
    contradiction
  have sound : ∀ t ∈ G, ∀ x, t.cert (localRun t (board A)) = some x → x = value A := by
    intro t ht x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact cert_sound D (S i) A hA ⟨a,q,hq,hqD,vrep⟩ (z i) x hx
  have ho := (stopped_replay G (board A) 0).1
  rw [Nat.add_zero] at ho
  change (output G (run (chain G) (fun _ => board A) (wait (board A) G))).getD 0 = _
  rw [ho]
  cases hh : first (board A) G with
  | none => contradiction
  | some x => exact first_sound _ _ _ sound x hh

/-- The rule stops at the first publicly certified interval, and its decoder
is exact with chance at least 5/6 when *any* one scheduled coordinate is
accurate enough. Earlier returns can only add successful tapes. -/
theorem success (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (A : MatrixInput n) (hA : Allowed .binary A) {q : ℕ} {a : ℤ}
    (hq : 0<q) (hqD : q≤D) (vrep : value A * (q:ℝ) = a)
    (j : Fin k) (hw : s j < 1/((q:ℝ)*D)) :
    5/6 ≤ (Measure.pi (fun i => (S i).law)).real
      {z | out D S z (observe (ask D S) (batches D S A z) A z) = value A} := by
  let G := good (S j) A
  have hm : MeasurableSet G := (Set.toFinite G).measurableSet
  have pre := (measurePreserving_eval (fun i => (S i).law) j).measure_preimage hm.nullMeasurableSet
  calc
    5/6 ≤ (S j).law.real G := good_prob _ A hA
    _ = (Measure.pi (fun i => (S i).law)).real ((fun z : Tape S => z j) ⁻¹' G) :=
      congrArg ENNReal.toReal pre.symm
    _ ≤ _ := measureReal_mono (fun z hz => correct_at D S A hA hq hqD vrep j hw z hz)
      (measure_ne_top _ _)

/-- For the publicly scheduled finest stage, the algorithm needs only the
cap on the denominator. A particular presentation of the value is needed
in the analysis of its expected stopping time, not for its correctness. -/
theorem success_bounded (D : ℕ) (S : (i : Fin k) → FareyStageFinite.Stage n (s i) (R i) (Q i))
    (A : MatrixInput n) (hA : Allowed .binary A)
    (hv : GapRationalReadout.BoundedFraction D (value A))
    (j : Fin k) (hw : s j < 1/(D:ℝ)^2) :
    5/6 ≤ (Measure.pi (fun i => (S i).law)).real
      {z | out D S z (observe (ask D S) (batches D S A z) A z) = value A} := by
  obtain ⟨a,q,hq,hqD,vrep⟩ := hv
  have hh : (0:ℝ) < q := by exact_mod_cast hq
  have hd : (q:ℝ) ≤ D := by exact_mod_cast hqD
  apply success D S A hA hq hqD vrep j
  refine hw.trans_le (one_div_le_one_div_of_le (mul_pos hh (hh.trans_le hd)) ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hd (hh.trans_le hd).le

#print axioms cert_at
#print axioms halt_iff
#print axioms paid_le
#print axioms batches_le
#print axioms success
#print axioms success_bounded
end
end Paper01.FareyGridProtocol
