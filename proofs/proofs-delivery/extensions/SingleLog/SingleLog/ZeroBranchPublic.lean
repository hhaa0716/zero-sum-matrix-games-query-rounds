import SingleLog.ZeroModel
import SingleLog.GuardedMain

/-! Public zero-error single-logarithmic bounds. The full-table cutoff
depends only on the public dimension and numerical parameters. -/
namespace Paper01.SingleLog.ZeroBranchPublic
open RectangleRun Paper01.Adaptive Parameters MeasureTheory
noncomputable section

private noncomputable abbrev finiteBallots (I : Type) [Fintype I] [DecidableEq I]
    (b K H M : ℕ) : Fintype (Fin b → Fin K → RoundedTrajectory.Pair I H M) := by
  letI : Fintype (Fin K → RoundedTrajectory.Pair I H M) := inferInstance
  infer_instance

/-- The input-independent zero-error joint protocol. Every private tape
returns a certified joint report. On each input the actual mean fee is at
most the smaller of the table size and fifteen times the dimension times
the compression length. -/
theorem joint (n T : ℕ) [NeZero n] (s : ℝ) (hs : 0≤s) (hT : 1<T)
    (hδ : 0<excess s T) (hδ₂ : excess s T≤2) :
    HasJointAlgorithm n s (2*T-1) (expectedCap n T (excess s T)) := by
  classical
  by_cases full : n ≤ T ∨ n ≤ compression n T (excess s T)
  · exact full_branch n T s hs hT full
  · let Ω := ScannerProtocol.Tape n T s
    let : Fintype (ScannerSpecialists.Ballots n T (ScannerProtocol.steps n T s)
        (ScannerProtocol.scale n (ScannerProtocol.horizon n T s)) (ScannerProtocol.horizon n T s)) :=
      finiteBallots (ScannerSpecialists.Copy n T) _ _ _ _
    let : MeasurableSpace Ω := ⊤
    let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
    apply of_protocol (Ω:=Ω) (GuardedMain.ask s hT hδ) (GuardedMain.decode s hT hδ)
    exact GuardedMain.protocol s hT hδ hδ₂

private theorem joint_cap (n T : ℕ) [NeZero n] (s : ℝ) (hs : 0≤s) (hT : 1<T)
    (hδ : 0<excess s T) (hδ₂ : excess s T≤2) :
    HasJointAlgorithm n s (2*T-1) (cap n T (excess s T)) := by
  apply relax (joint n T s hs hT hδ hδ₂) le_rfl
  exact_mod_cast expectedCap_le_cap n T (excess s T)

/-- Finite stage-count versus expected-payment tradeoff. -/
theorem tradeoff (n T : ℕ) [NeZero n] (s : ℝ) (hs : 0≤s) (hT : 1<T)
    (hδ : 0<excess s T) (hδ₂ : excess s T≤2) :
    HasJointAlgorithm n s (2*T-1)
      (26640*n*T^2*Real.log (2*(n:ℝ))/(excess s T)^2) := by
  apply relax (joint_cap n T s hs hT hδ hδ₂) le_rfl
  exact (le_div_iff₀ (pow_pos hδ 2)).mpr
    (cap_bound (NeZero.pos n) (by omega) hδ hδ₂)

/-- Five-batch window with pathwise accuracy and a single-logarithmic
expected cost on every board. -/
theorem window (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hs1 : s≤1) :
    HasJointAlgorithm n s (2*⌈1/s⌉₊+3) (426240*n*Real.log (2*(n:ℝ))/s^4) := by
  obtain ⟨lower,upper,_,batch⟩ := window_parameters hs hs1
  have ht : 1 < windowStages s := by unfold windowStages; omega
  exact relax (joint_cap n _ s hs.le ht (hs.trans_le lower) upper) batch.le
    (window_cap (NeZero.pos n) hs hs1)

/-- Classical expected query order at fixed positive margin up to one. -/
theorem classical_budget (n : ℕ) [NeZero n] {s γ : ℝ} (hs : 0<s) (hs1 : s≤1)
    (hγ : 0<γ) (hγ1 : γ≤1) :
    HasJointAlgorithm n s (2*⌈(1+γ)/s⌉₊+1)
      (426240*n*Real.log (2*(n:ℝ))/(γ^2*s^2)) := by
  obtain ⟨lower,upper,_,batch⟩ := classical_parameters hs hs1 hγ hγ1
  have ceilPos : 0 < ⌈(1+γ)/s⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have ht : 1 < classicalStages s γ := by unfold classicalStages; omega
  exact relax (joint_cap n _ s hs.le ht (hγ.trans_le lower) upper) batch.le
    (classical_cap (NeZero.pos n) hs hs1 hγ hγ1)

/-- The classical-order corollary for every positive fixed margin. -/
theorem classical_all_margins (n : ℕ) [NeZero n] {s γ : ℝ} (hs : 0<s)
    (hs1 : s≤1) (hγ : 0<γ) :
    HasJointAlgorithm n s (2*⌈(1+γ)/s⌉₊+1)
      (426240*n*Real.log (2*(n:ℝ))/((min γ 1)^2*s^2)) := by
  have smaller := classical_budget n hs hs1 (lt_min hγ (by norm_num : (0:ℝ)<1))
    (min_le_right γ 1)
  have ratio : (1+min γ 1)/s ≤ (1+γ)/s :=
    div_le_div_of_nonneg_right (add_le_add_right (min_le_left γ 1) _) hs.le
  apply relax smaller _ le_rfl
  have ceilings := Nat.ceil_mono ratio
  omega

#print axioms joint
#print axioms tradeoff
#print axioms window
#print axioms classical_budget
#print axioms classical_all_margins
end
end Paper01.SingleLog.ZeroBranchPublic
