import SingleLog.ScannerOverflow
import SingleLog.ScannerJointMoment
import SingleLog.ScannerQuietBounds
import SingleLog.RawDecoder

/-! The input-independent ballot rule with the paper's parameter choices.
The cost, wealth event and decoded output use one product of two samples and
the complete chronological ballot array. -/
namespace Paper01.SingleLog.ScannerProtocol
open Parameters SpecialistRates ScannerSpecialists ScannerOverflow ScannerRawTape
open Paper01.Adaptive RectangleRun RectangleMean ScanDecoder MeasureTheory
noncomputable section

abbrev steps (n T : ℕ) (s : ℝ) := samples n T (excess s T)
abbrev length (n T : ℕ) (s : ℝ) := compression n T (excess s T)
abbrev seed (n T : ℕ) (s : ℝ) := seedSize n (length n T s)
def scale (n M : ℕ) := 64*M*(2*n)^3*2^M
abbrev horizon (n T : ℕ) (s : ℝ) := T*steps n T s
abbrev Tape (n T : ℕ) (s : ℝ) :=
  FullTape n T (steps n T s) (seed n T s) (scale n (horizon n T s))

private noncomputable abbrev finiteBallots (I : Type*) [Fintype I] [DecidableEq I] (b K H M : ℕ) :
    Fintype (Fin b → Fin K → RoundedTrajectory.Pair I H M) := by
  letI : Fintype (Fin K → RoundedTrajectory.Pair I H M) := inferInstance
  infer_instance

private noncomputable instance {n T K H M : ℕ} : Fintype (Ballots n T K H M) :=
  finiteBallots (Copy n T) T K H M

theorem scale_bound {n M : ℕ} (hn : 0<n) (hM : 0<M) : 2^M ≤ scale n M := by
  unfold scale
  have h : 0 < 64*M*(2*n)^3 := by positivity
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^M) h

theorem seed_pos {n T : ℕ} (hn : 0<n) (hT : 1<T) (s : ℝ) : 0 < seed n T s := by
  have ht : 0<T := by omega
  have hd : 0<length n T s := Nat.mul_pos ht (Nat.succ_pos _)
  exact Nat.ceil_pos.mpr (Real.sqrt_pos_of_pos (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)))

variable {n T : ℕ} [NeZero n] (s : ℝ) (hT : 1<T) (hδ : 0<excess s T)

def localRule (w : Tape n T s) :=
  let hp := samples_pos (NeZero.pos n) hT hδ
  scanner w.1.1 w.1.2 (seed_pos (NeZero.pos n) hT s) hT
    (scale_bound (NeZero.pos n) (Nat.mul_pos (by omega : 0<T) hp)) (rate T (excess s T)) w.2

def budget (n T : ℕ) (s : ℝ) := min (n*n) (45*n*length n T s)

/-- For each legal board the same protocol attains value and full-gap
accuracy simultaneously, while every private tape obeys the stated cap. -/
theorem protocol [MeasurableSpace (Tape n T s)] [MeasurableSingletonClass (Tape n T s)]
    (hδ₂ : excess s T ≤ 2) (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1) :
    let Ω := Tape n T s
    let μ := (PMF.uniformOfFintype Ω).toMeasure
    let F := localRule s hT hδ (n:=n)
    let hK := samples_pos (NeZero.pos n) hT hδ
    (∀ w, let tr := run (ask (F w) (budget n T s)) (fun _ => A) (2*T-1)
          tr.length = 2*T-1 ∧ queryCount tr ≤ budget n T s) ∧
      (2:ℝ)/3 ≤ μ.real {w | ExactBranch.jointGood A s (decode (F w) hT hK
        (run (ask (F w) (budget n T s)) (fun _ => A) (2*T-1)))} := by
  let K := steps n T s
  let M := T*K
  let d := length n T s
  let η := rate T (excess s T)
  have hn : 0<n := NeZero.pos n
  have hK : 0<K := samples_pos hn hT hδ
  have hTp : 0<T := by omega
  have hd : 0<d := Nat.mul_pos hTp (Nat.succ_pos _)
  have hm := seed_pos hn hT s
  have hH := scale_bound hn (Nat.mul_pos hTp hK)
  have hη : 0≤η ∧ η≤1/2 := ⟨(rate_bounds hT hδ hδ₂).1.le,(rate_bounds hT hδ hδ₂).2⟩
  have lim : (T-1)*K ≤ M := Nat.mul_le_mul_right K (Nat.sub_le _ _)
  have comp : (T-1)*(K+1) ≤ d := Nat.mul_le_mul_right (K+1) (Nat.sub_le _ _)
  have small : K*(T-1) ≤ d := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left (T-1) (Nat.le_succ K)).trans comp
  have mom := ScannerJointMoment.paired_measure hT hH η hη hd hm A (T-1) lim comp
  let bad (w : Tape n T s) :=
    crossTest w.1.1 w.1.2 hm hT hH η w.2 (Parameters.threshold n T)
  apply RawDecoder.raw_performance (PMF.uniformOfFintype (Tape n T s)).toMeasure d
    (localRule s hT hδ) bad hT hK hd small s A hA
  · intro w hw
    exact ScannerQuietBounds.certificate w.1.1 w.1.2 hn hm hT hH s hδ hδ₂ w.2 A hA hw
  · exact mom.1
  · exact mom.2
  · exact (measure_full hm hT hK hH η hη le_rfl A).2

#print axioms protocol
end
end Paper01.SingleLog.ScannerProtocol
