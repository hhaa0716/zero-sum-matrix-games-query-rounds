import SingleLog.ScannerProtocol

/-! The single-logarithmic bounds for the actual bounded-error protocol
on every positive dimension. All private randomness, the batch horizon,
the query rule and the joint decoder are chosen before the input. -/
namespace Paper01.SingleLog.ScannerMain
open RectangleRun Paper01.Adaptive MeasureTheory Parameters
noncomputable section

/-- Uniform probability on a finite private tape with its discrete σ-algebra. -/
def tapeMass {Ω : Type} [Fintype Ω] [Nonempty Ω] (event : Set Ω) : ℝ :=
  letI : MeasurableSpace Ω := ⊤
  (PMF.uniformOfFintype Ω).toMeasure.real event

private theorem tapeMass_univ {Ω : Type} [Fintype Ω] [Nonempty Ω] :
    tapeMass (Set.univ : Set Ω) = 1 := by
  simp [tapeMass]

/-- One rule and one joint, transcript-only decoder for all bounded rational
boards of the specified dimension. The real cost bound and the integer
full-table bound both hold on every private tape. -/
def HasJointAlgorithm (n : ℕ) [NeZero n] (s : ℝ) (batches : ℕ) (q : ℝ) : Prop :=
  ∃ (Ω : Type) (fin : Fintype Ω) (inh : Nonempty Ω) (b : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (decode : Ω → Transcript (Cell n) ℚ → ExactBranch.Report n),
    b ≤ batches ∧ ∀ A : Table n, (∀ c, 0≤A c ∧ A c≤1) →
      (∀ w, let tr := run (ask w) (fun _ => A) b
            tr.length = b ∧ queryCount tr ≤ n*n ∧ (queryCount tr : ℝ) ≤ q) ∧
      (2:ℝ)/3 ≤ @tapeMass Ω fin inh
        {w | ExactBranch.jointGood A s (decode w (run (ask w) (fun _ => A) b))}

private theorem relax {n : ℕ} [NeZero n] {s q q' : ℝ} {b b' : ℕ}
    (alg : HasJointAlgorithm n s b q) (hb : b ≤ b') (hq : q ≤ q') :
    HasJointAlgorithm n s b' q' := by
  obtain ⟨Ω,fin,inh,t,ask,decode,ht,good⟩ := alg
  refine ⟨Ω,fin,inh,t,ask,decode,ht.trans hb,fun A hA => ?_⟩
  obtain ⟨path,prob⟩ := good A hA
  exact ⟨fun w => ⟨(path w).1,(path w).2.1,(path w).2.2.trans hq⟩,prob⟩

private noncomputable abbrev finiteBallots (I : Type) [Fintype I] [DecidableEq I]
    (b K H M : ℕ) : Fintype (Fin b → Fin K → RoundedTrajectory.Pair I H M) := by
  letI : Fintype (Fin K → RoundedTrajectory.Pair I H M) := inferInstance
  infer_instance

/-- The full-read cutoffs and the ballot branch use the same report type.
The cutoff is decided from the public parameters before any query. -/
theorem joint (n T : ℕ) [NeZero n] (s : ℝ) (hs : 0≤s) (hT : 1<T)
    (hδ : 0<excess s T) (hδ₂ : excess s T≤2) :
    HasJointAlgorithm n s (2*T-1) (cap n T (excess s T)) := by
  classical
  by_cases full : n ≤ T ∨ n ≤ compression n T (excess s T)
  · refine ⟨Unit,inferInstance,inferInstance,1,fun _ => ExactBranch.fullAsk n,
      fun _ => ExactBranch.fullDecode n,by omega,fun A _ => ?_⟩
    obtain ⟨len,cost,v,gap⟩ := ExactBranch.actual_full_batch n A
    have correct : ExactBranch.jointGood A s
        (ExactBranch.fullDecode n (run (ExactBranch.fullAsk n) (fun _ => A) 1)) := by
      refine ⟨?_,gap.trans hs⟩
      rw [v,sub_self,abs_zero]
      positivity
    refine ⟨fun _ => ⟨len,cost,?_⟩,?_⟩
    · rw [cap_full_read full]
      exact_mod_cast cost
    · simpa only [correct,Set.ofPred_true,tapeMass_univ] using
        (by norm_num : (2:ℝ)/3 ≤ 1)
  · let Ω := ScannerProtocol.Tape n T s
    let : Fintype (ScannerSpecialists.Ballots n T (ScannerProtocol.steps n T s)
        (ScannerProtocol.scale n (ScannerProtocol.horizon n T s)) (ScannerProtocol.horizon n T s)) :=
      finiteBallots (ScannerSpecialists.Copy n T) _ _ _ _
    let : MeasurableSpace Ω := ⊤
    let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
    let F := ScannerProtocol.localRule s hT hδ (n:=n)
    let hK := SpecialistRates.samples_pos (NeZero.pos n) hT hδ
    let Q := ScannerProtocol.budget n T s
    refine ⟨Ω,inferInstance,inferInstance,2*T-1,fun w => ScanDecoder.ask (F w) Q,
      fun w => ScanDecoder.decode (F w) hT hK,le_rfl,fun A hA => ?_⟩
    obtain ⟨path,prob⟩ := ScannerProtocol.protocol s hT hδ hδ₂ A hA
    have eq : cap n T (excess s T) = Q := if_neg (fun h => full (Or.inl h))
    refine ⟨fun w => ⟨(path w).1,(path w).2.trans (min_le_left _ _),?_⟩,prob⟩
    rw [eq]
    exact_mod_cast (path w).2

/-- The finite tradeoff preceding both printed choices of the stage count. -/
theorem tradeoff (n T : ℕ) [NeZero n] (s : ℝ) (hs : 0≤s) (hT : 1<T)
    (hδ : 0<excess s T) (hδ₂ : excess s T≤2) :
    HasJointAlgorithm n s (2*T-1)
      (26640*n*T^2*Real.log (2*(n:ℝ))/(excess s T)^2) := by
  apply relax (joint n T s hs hT hδ hδ₂) le_rfl
  exact (le_div_iff₀ (pow_pos hδ 2)).mpr
    (cap_bound (NeZero.pos n) (by omega) hδ hδ₂)

/-- Five-batch-window upper bound, simultaneous in value and strategies. -/
theorem window (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hs1 : s≤1) :
    HasJointAlgorithm n s (2*⌈1/s⌉₊+3) (426240*n*Real.log (2*(n:ℝ))/s^4) := by
  obtain ⟨lower,upper,_,batch⟩ := window_parameters hs hs1
  have ht : 1 < windowStages s := by unfold windowStages; omega
  exact relax (joint n _ s hs.le ht (hs.trans_le lower) upper) batch.le
    (window_cap (NeZero.pos n) hs hs1)

/-- Classical single-logarithmic query count at a fixed accuracy margin. -/
theorem classical_budget (n : ℕ) [NeZero n] {s γ : ℝ} (hs : 0<s) (hs1 : s≤1)
    (hγ : 0<γ) (hγ1 : γ≤1) :
    HasJointAlgorithm n s (2*⌈(1+γ)/s⌉₊+1)
      (426240*n*Real.log (2*(n:ℝ))/(γ^2*s^2)) := by
  obtain ⟨lower,upper,_,batch⟩ := classical_parameters hs hs1 hγ hγ1
  have ceilPos : 0 < ⌈(1+γ)/s⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have ht : 1 < classicalStages s γ := by unfold classicalStages; omega
  exact relax (joint n _ s hs.le ht (hγ.trans_le lower) upper) batch.le
    (classical_cap (NeZero.pos n) hs hs1 hγ hγ1)

/-- Every fixed positive margin is allowed. Above one the rule for
margin one already meets the requested batch limit. -/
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
end Paper01.SingleLog.ScannerMain
