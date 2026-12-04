import SingleLog.ScannerProtocol
import SingleLog.GuardedReplay
import SingleLog.CorrectedZeroOutput

/-! A joint transcript algorithm with pathwise accuracy and per-board
expected cost. The stage selector repairs individual proposed microsteps
inside their current paid rectangle. -/
namespace Paper01.SingleLog.GuardedMain
open ScannerSpecialists ScannerProtocol Parameters SpecialistRates
open RectangleRun RectangleMean Paper01.Adaptive MeasureTheory
noncomputable section
open scoped Classical
variable {n T : ℕ} [NeZero n] (s : ℝ) (hT : 1<T) (hδ : 0<excess s T)

private noncomputable abbrev finiteBallots (I : Type*) [Fintype I] [DecidableEq I]
    (b K H M : ℕ) : Fintype (Fin b → Fin K → RoundedTrajectory.Pair I H M) := by
  letI : Fintype (Fin K → RoundedTrajectory.Pair I H M) := inferInstance
  infer_instance

private noncomputable instance {n T K H M : ℕ} : Fintype (Ballots n T K H M) :=
  finiteBallots (Copy n T) T K H M

def correctedRule (w : Tape n T s) :=
  let hp := samples_pos (NeZero.pos n) hT hδ
  GuardedScanner.localScanner w.1.1 w.1.2 (seed_pos (NeZero.pos n) hT s) hT
    (scale_bound (NeZero.pos n) (Nat.mul_pos (by omega : 0<T) hp))
    (rate T (excess s T)) w.2 (Parameters.threshold n T)

def ask (w : Tape n T s) := RectangleMean.ask (correctedRule s hT hδ w).algorithm

def decode (w : Tape n T s) := CorrectedZeroOutput.decode (correctedRule s hT hδ w) hT
  (samples_pos (NeZero.pos n) hT hδ)

theorem protocol [MeasurableSpace (Tape n T s)] [MeasurableSingletonClass (Tape n T s)]
    (hδ₂ : excess s T ≤ 2) (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1) :
    let Ω := Tape n T s
    let μ := (PMF.uniformOfFintype Ω).toMeasure
    let tr := fun w => run (ask s hT hδ w) (fun _ => A) (2*T-1)
    (∀ w, (tr w).length = 2*T-1 ∧ queryCount (tr w) ≤ n*n ∧
        ExactBranch.jointGood A s (decode s hT hδ w (tr w))) ∧
      (∫ w, (queryCount (tr w):ℝ) ∂μ) ≤ 15*n*ScannerProtocol.length n T s := by
  let K := steps n T s
  let d := ScannerProtocol.length n T s
  let M := T*K
  let η := rate T (excess s T)
  let B := Parameters.threshold n T
  have hn := NeZero.pos n
  have hK : 0<K := samples_pos hn hT hδ
  have hTp : 0<T := by omega
  have hd : 0<d := Nat.mul_pos hTp (Nat.succ_pos _)
  have hm := seed_pos hn hT s
  have hH := scale_bound hn (Nat.mul_pos hTp hK)
  have hη : 0≤η ∧ η≤1/2 := ⟨(rate_bounds hT hδ hδ₂).1.le,(rate_bounds hT hδ hδ₂).2⟩
  have hmicro : (T-1)*K ≤ M := Nat.mul_le_mul_right K (Nat.sub_le _ _)
  have hcompress : (T-1)*(K+1) ≤ d := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hkt : K*(T-1)≤d := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ K)).trans hcompress
  let μ := (PMF.uniformOfFintype (Tape n T s)).toMeasure
  let base := localRule s hT hδ (n:=n)
  let g (w : Tape n T s) := GuardedScanner.phase w.1.1 w.1.2 hm hT hH η w.2 B
  let test (w : Tape n T s) := ScannerRawTape.crossTest w.1.1 w.1.2 hm hT hH η w.2 B
  have mom := ScannerJointMoment.paired_measure hT hH η hη hd hm A (T-1) hmicro hcompress
  have rare : Area.mean (fun w : Tape n T s => μ.real {w})
      (fun w => if (base w).algorithm.triggered (test w) A (T-1) then 1 else 0) ≤
        1/(8*(2*(n:ℝ))^3) := by
    dsimp only [μ]
    rw [ScannerJointMoment.uniform_measure_mean]
    exact (ScannerOverflow.uniform_full hm hT hK hH η hη le_rfl A).1
  have out := CorrectedZeroOutput.corrected_zero_error μ d base g test hT hK hd hkt s A hA
    (fun w => GuardedReplay.certificate w.1.1 w.1.2 hn hm hT hH s hδ hδ₂ le_rfl w.2 A hA)
    (fun w st bd => GuardedScanner.same_quiet w.1.1 w.1.2 hm hT hH η w.2 B st bd)
    mom.1 mom.2 rare
  refine ⟨?_,out.2⟩
  intro w
  refine ⟨(out.1 w).1,?_,(out.1 w).2⟩
  let F := (correctedRule s hT hδ w).algorithm
  change queryCount (run (RectangleMean.ask F) (fun _ => A) (2*T-1)) ≤ _
  rw [show 2*T-1 = 2*(T-1)+1 by omega]
  change RectangleMean.paid F A (T-1) ≤ _
  rw [paid_eq_distinct]
  simpa only [Protocol.distinct, Fintype.card_prod, Fintype.card_fin] using
    Finset.card_le_univ ((Finset.range (2*(T-1)+1)).biUnion (F.batch A))

#print axioms protocol
end
end Paper01.SingleLog.GuardedMain
