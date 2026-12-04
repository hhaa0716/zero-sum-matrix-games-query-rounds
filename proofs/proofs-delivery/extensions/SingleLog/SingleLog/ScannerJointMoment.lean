import SingleLog.ScannerSampleMoment

/-! The two marginal estimates are bounds on the very same finite product
law: independent row slots, column slots and ballot permutations. -/
namespace Paper01.SingleLog.ScannerJointMoment
open PrivateTape RectangleRun CumulativeScan ScannerSpecialists ScannerDeletion Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section

abbrev Sample (n m : ℕ) := Fin m → Fin n
abbrev Draw (n m : ℕ) (B : Type) := Sample n m × (Sample n m × B)

private theorem unif_le {U : Type} [Fintype U] [Nonempty U] {f : U → ℝ} {c : ℝ}
    (h : ∀ u, f u ≤ c) : uniform f ≤ c := by
  rw [←uniform_const (U:=U) c]
  exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => h u) (Nat.cast_nonneg _)

private theorem swap {U V : Type} [Fintype U] [Fintype V] (f : U → V → ℝ) :
    uniform (fun u => uniform (fun v => f u v)) = uniform (fun v => uniform (fun u => f u v)) := by
  simp only [uniform, ←sum_div]
  rw [sum_comm]
  ring

theorem uniform_measure_mean {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (f : U → ℝ) :
    Area.mean (fun u => (PMF.uniformOfFintype U).toMeasure.real {u}) f = uniform f := by
  rw [← uniform_integral, integral_fintype Integrable.of_finite]
  rfl

/-- The ballot type B may package several independent orders. Given its
value, both conditional bounds still hold for every fixed opposing sample. -/
theorem all_tapes {n T K H M : ℕ} {B : Type} [Fintype B] [Nonempty B] [NeZero n]
    (P : B → Setting n T K H M) (d t : ℕ) (hd : 0<d) (hm : 0<RectangleMean.seedSize n d)
    (A : Table n) (hη : ∀ b, 0≤(P b).rate ∧ (P b).rate≤1/2)
    (horizon : t*K≤M) (compress : t*(K+1)≤d) :
    let Ω := Draw n (RectangleMean.seedSize n d) B
    let state (w : Ω) := (P w.2.2).state ⟨_,hm,w.1,w.2.1⟩ A t
    uniform (fun w : Ω => ((state w).rowViol.card:ℝ)^2) ≤ 2*n*d ∧
      uniform (fun w : Ω => ((state w).colViol.card:ℝ)^2) ≤ 2*n*d := by
  let X := Sample n (RectangleMean.seedSize n d)
  let rb (r c : X) (b : B) : ℝ := (((P b).state ⟨_,hm,r,c⟩ A t).rowViol.card:ℝ)^2
  let cb (r c : X) (b : B) : ℝ := (((P b).state ⟨_,hm,r,c⟩ A t).colViol.card:ℝ)^2
  have both (b : B) (opponent : X) := ScannerSampleMoment.actual_marginals (P b)
    (Nat.pos_of_ne_zero (NeZero.ne n)) d hd hm opponent A t (hη b) horizon compress
  change uniform (fun w : X × (X × B) => rb w.1 w.2.1 w.2.2) ≤ _ ∧
    uniform (fun w : X × (X × B) => cb w.1 w.2.1 w.2.2) ≤ _
  constructor
  · rw [uniform_prod, swap]
    apply unif_le
    intro cb'
    exact (both cb'.2 cb'.1).1
  · rw [uniform_prod]
    apply unif_le
    intro r
    rw [uniform_prod, swap]
    apply unif_le
    intro b
    exact (both b r).2

#print axioms all_tapes

private noncomputable abbrev finiteBallots (I : Type*) [Fintype I] [DecidableEq I]
    (T K H M : ℕ) : Fintype (Fin T → Fin K → RoundedTrajectory.Pair I H M) := by
  letI : Fintype (Fin K → RoundedTrajectory.Pair I H M) := inferInstance
  infer_instance

private noncomputable instance {n T K H M : ℕ} : Fintype (Ballots n T K H M) :=
  finiteBallots (Copy n T) T K H M

/-- The left-associated product is the same tape representation used by
the scanner's wealth-overflow estimate and its original transcript decoder. -/
theorem paired_measure {n T K H M d : ℕ} [NeZero n] (hT : 1<T) (hH : 2^M≤H)
    (η : ℝ) (hη : 0≤η ∧ η≤1/2) (hd : 0<d) (hm : 0<RectangleMean.seedSize n d)
    (A : Table n) (t : ℕ) (horizon : t*K≤M) (compress : t*(K+1)≤d)
    [MeasurableSpace ((Sample n (RectangleMean.seedSize n d) ×
        Sample n (RectangleMean.seedSize n d)) × Ballots n T K H M)]
    [MeasurableSingletonClass ((Sample n (RectangleMean.seedSize n d) ×
        Sample n (RectangleMean.seedSize n d)) × Ballots n T K H M)] :
    let X := Sample n (RectangleMean.seedSize n d)
    let Ω := (X × X) × Ballots n T K H M
    let μ := (PMF.uniformOfFintype Ω).toMeasure
    let F (w : Ω) := scanner w.1.1 w.1.2 hm hT hH η w.2
    Area.mean (fun w : Ω => μ.real {w})
        (fun w => (((F w).algorithm.stage A t).rowViol.card:ℝ)^2) ≤ 2*n*d ∧
      Area.mean (fun w : Ω => μ.real {w})
        (fun w => (((F w).algorithm.stage A t).colViol.card:ℝ)^2) ≤ 2*n*d := by
  let X := Sample n (RectangleMean.seedSize n d)
  let B := Ballots n T K H M
  let P (b : B) : Setting n T K H M := ⟨hT,hH,η,b⟩
  have hh := all_tapes P d t hd hm A (fun _ => hη) horizon compress
  let row (q : X × (X × B)) : ℝ := (((P q.2.2).state ⟨_,hm,q.1,q.2.1⟩ A t).rowViol.card:ℝ)^2
  let col (q : X × (X × B)) : ℝ := (((P q.2.2).state ⟨_,hm,q.1,q.2.1⟩ A t).colViol.card:ℝ)^2
  let e := Equiv.prodAssoc X X B
  dsimp only
  rw [uniform_measure_mean,uniform_measure_mean]
  change uniform (fun p => row (e p)) ≤ _ ∧ uniform (fun p => col (e p)) ≤ _
  simpa only [IndexedTape.uniform_equiv] using
    (show uniform row ≤ _ ∧ uniform col ≤ _ from hh)

#print axioms paired_measure
end
end Paper01.SingleLog.ScannerJointMoment
