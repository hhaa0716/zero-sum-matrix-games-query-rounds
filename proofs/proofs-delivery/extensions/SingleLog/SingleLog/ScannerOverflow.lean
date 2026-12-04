import SingleLog.ScannerRawTape
import SingleLog.AdaptiveBallotBlocks
import SingleLog.Parameters

/-! Crossing probability for the very same taped scanner that supplies the
paid entries and the decoded report. -/
namespace Paper01.SingleLog.ScannerOverflow
open ScannerSpecialists ScannerRawTape RectangleRun CumulativeScan RoundedTrajectory PrivateTape
open scoped Classical
noncomputable section

variable {n T K m H M : ℕ}

private noncomputable abbrev finiteBallots (I : Type*) [Fintype I] [DecidableEq I] (b K H M : ℕ) :
    Fintype (Fin b → Fin K → Pair I H M) := by
  letI : Fintype (Fin K → Pair I H M) := inferInstance
  infer_instance

private noncomputable instance ballotsFintype {n T K H M : ℕ} :
    Fintype (Ballots n T K H M) := finiteBallots (Copy n T) T K H M

private theorem threshold_eq (n T : ℕ) :
    Parameters.threshold n T = 32*(Fintype.card (Copy n T) : ℝ)*(2*(n:ℝ))^3 := by
  simp [Parameters.threshold, Copy, mul_assoc]

def overflow (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (A : Table n) (z : Ballots n T K H M) : Prop :=
  (scanner rs cs hm hT hH η z).algorithm.triggered
    (crossTest rs cs hm hT hH η z (Parameters.threshold n T)) A (T-1)

private theorem same_micro (hH : 2^M ≤ H) (η : ℝ) (C : Controller (Copy n T) Unit)
    (x : Wealth n T) (u : Orders n T K H M) (t j : ℕ) (hj : j ≤ K) :
    ScannerSpecialists.micro hH η C x (extendOrders u) t j =
      BlockStopped.micro hH η C x (BlockStopped.stream u) t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < K := by omega
    simp only [ScannerSpecialists.micro, BlockStopped.micro, ih lt.le, extendOrders,
      BlockStopped.stream, lt, ↓reduceDIte]

/-- Conditioning on *any* two initial samples, every rectangle, including
the last one, uses the corresponding uniform block of the same private orders. -/
theorem fixed_seeds (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hK : 0<K)
    (hn : 0<n) (hH : 2^(T*K) ≤ H) (η : ℝ) (hη : 0≤η ∧ η≤1/2)
    (enough : 64*(T*K)*(2*n)^3*2^(T*K) ≤ H) (A : Table n) :
    let p := uniform (fun z : Ballots n T K H (T*K) =>
      if overflow rs cs hm hT hH η A z then (1:ℝ) else 0)
    p ≤ 1/(8*(2*(n:ℝ))^3) ∧ p ≤ 1/64 := by
  let next := blockNext rs cs hm hT hH η A (K:=K)
  let ctrl := blockController rs cs hm hT A
  let wealth (s : ScanState n T) := s.memory
  let ok (a : ℕ) (s : ScanState n T) := s.time = a
  let bad (w : Ballots n T K H (T*K)) :=
    ∃ a : Fin T,
      let s := BlockStage.stepNat next (initial n T) (BlockStage.streamNat w) a.val
      BlockStopped.hit hH η (ctrl a s) (wealth s) (a.val*K) (Parameters.threshold n T) (w a)
  have eqv (w) : overflow rs cs hm hT hH η A w ↔ bad w := by
    refine (triggered_iff rs cs hm hT hH η (Parameters.threshold n T) A w).trans ?_
    rw [BlockStage.occurs_iff]
    change (∃ a : Fin T, ∃ j ≤ K, _) ↔ _
    constructor
    · rintro ⟨a,j,hj,h⟩
      refine ⟨a,j,hj,?_⟩
      rw [← same_micro hH η _ _ (w a) (a.val*K) j hj]
      exact h
    · rintro ⟨a,j,hj,h⟩
      refine ⟨a,j,hj,?_⟩
      rw [same_micro hH η _ _ (w a) (a.val*K) j hj]
      exact h
  have okNext (a : ℕ) (_ : a<T) (x : ScanState n T) (hx : ok a x) (u) :
      ok (a+1) (next a x u) := congrArg Nat.succ hx
  have continues (a : ℕ) (ha : a<T) (x : ScanState n T) (hx : ok a x) (u) :
      wealth (next a x u) =
        BlockStopped.micro hH η (ctrl a x) (wealth x) (BlockStopped.stream u) (a*K) K :=
    (blockNext_memory rs cs hm hT hH η A a ha x hx u).trans (same_micro _ _ _ _ _ _ _ le_rfl)
  have bound := AdaptiveBallotBlocks.probability hH η hη hn
    (Nat.mul_pos (by omega) hK) enough wealth ctrl next ok (initial n T) rfl rfl okNext continues
  change uniform (fun z => if overflow rs cs hm hT hH η A z then (1:ℝ) else 0) ≤ _ ∧
      uniform (fun z => if overflow rs cs hm hT hH η A z then (1:ℝ) else 0) ≤ _
  simp only [eqv]
  dsimp only [bad]
  rw [threshold_eq]
  convert! bound using 1

abbrev SeedPair (n m : ℕ) := (Fin m → Fin n) × (Fin m → Fin n)
abbrev FullTape (n T K m H : ℕ) := SeedPair n m × Ballots n T K H (T*K)

theorem uniform_full [NeZero n] (hm : 0<m) (hT : 1<T) (hK : 0<K) (hH : 2^(T*K) ≤ H)
    (η : ℝ) (hη : 0≤η ∧ η≤1/2) (enough : 64*(T*K)*(2*n)^3*2^(T*K) ≤ H)
    (A : Table n) :
    let p := uniform (fun w : FullTape n T K m H =>
      if overflow w.1.1 w.1.2 hm hT hH η A w.2 then (1:ℝ) else 0)
    p ≤ 1/(8*(2*(n:ℝ))^3) ∧ p ≤ 1/64 := by
  let cond (q : SeedPair n m) := uniform (fun z : Ballots n T K H (T*K) =>
    if overflow q.1 q.2 hm hT hH η A z then (1:ℝ) else 0)
  have lift (b : ℝ) (h : ∀ q, cond q ≤ b) : uniform cond ≤ b := by
    rw [← uniform_const (U:=SeedPair n m) b]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => h q) (Nat.cast_nonneg _)
  dsimp only
  rw [uniform_prod]
  exact ⟨lift _ (fun q => (fixed_seeds q.1 q.2 hm hT hK (NeZero.pos n) hH η hη enough A).1),
    lift _ (fun q => (fixed_seeds q.1 q.2 hm hT hK (NeZero.pos n) hH η hη enough A).2)⟩

open MeasureTheory

/-- The event is the original scanner's local wealth test at a rectangle
reached in at most T phases. This bound can be used directly in the
raw decoder with its hard budget or in the corrected zero-error cost. -/
theorem measure_full [NeZero n] [MeasurableSpace (FullTape n T K m H)]
    [MeasurableSingletonClass (FullTape n T K m H)]
    (hm : 0<m) (hT : 1<T) (hK : 0<K) (hH : 2^(T*K) ≤ H)
    (η : ℝ) (hη : 0≤η ∧ η≤1/2) (enough : 64*(T*K)*(2*n)^3*2^(T*K) ≤ H)
    (A : Table n) :
    let p := (PMF.uniformOfFintype (FullTape n T K m H)).toMeasure.real
      {w | (scanner w.1.1 w.1.2 hm hT hH η w.2).algorithm.triggered
        (crossTest w.1.1 w.1.2 hm hT hH η w.2 (Parameters.threshold n T)) A (T-1)}
    p ≤ 1/(8*(2*(n:ℝ))^3) ∧ p ≤ 1/64 := by
  dsimp only
  rw [IndexedTape.uniform_probability_event]
  exact uniform_full hm hT hK hH η hη enough A

#print axioms fixed_seeds
#print axioms uniform_full
#print axioms measure_full
end
end Paper01.SingleLog.ScannerOverflow
