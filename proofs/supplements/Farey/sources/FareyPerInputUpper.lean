import FareyCutoff
import FareyGridProtocol
import FareyStageExpectation

/-! The multiscale upper half of Appendix E. The rule, stopping test and
decoder are chosen before the board and before its true denominator. The
private tape law is finite, so both the end-user winning event and the
first stopping time are measurable. -/
namespace Paper01.FareyPerInputUpper
open MeasureTheory Filter Adaptive ValueQueryModel PathCollision BinaryReduction.WholeWindow
open FareyGridProtocol FareyCutoff
open scoped Classical
noncomputable section

structure Protocol (n : ℕ) where
  Tape : Type
  [tapeFintype : Fintype Tape]
  [tapeMeasurable : MeasurableSpace Tape]
  [tapeSingleton : MeasurableSingletonClass Tape]
  law : Measure Tape
  [lawProb : IsProbabilityMeasure law]
  ask : Tape → Rule (Cell n) ℚ
  halt : Tape → Transcript (Cell n) ℚ → Bool
  out : Tape → Transcript (Cell n) ℚ → ℝ

attribute [instance] Protocol.tapeFintype Protocol.tapeMeasurable Protocol.tapeSingleton
  Protocol.lawProb

/-- A single protocol per pair (n,D). The batched query oracle and all
three user-visible actions live outside the input quantifier. The formula
for t may depend on the board but the public prefix test must recognize it
at every horizon. Every path, including every failure, obeys the hard caps. -/
def Available (n D : ℕ) [NeZero n] (R Q : ℝ) : Prop :=
  ∃ P : Protocol n, ∀ A : MatrixInput n, Allowed .binary A →
    ∃ t : P.Tape → ℕ,
      (∀ z h, P.halt z (observe P.ask h A z) = true ↔ t z ≤ h) ∧
      (∀ z, (t z : ℝ) ≤ R ∧ (queryCount (observe P.ask (t z) A z) : ℝ) ≤ Q) ∧
      (GapRationalReadout.BoundedFraction D (value A) →
        5/6 ≤ P.law.real {z | P.out z (observe P.ask (t z) A z) = value A}) ∧
      (∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ D → value A * (q:ℝ) = a →
        (∫ z, (t z : ℝ) ∂P.law) ≤ 20500 * q * D)

private theorem geometric_charge (d : ℕ) (hd : 0 < d) :
    (∑ j ∈ Finset.range (cut d), (2050:ℝ)*2^j) + 3/2 * (2050*2^(cut d)) ≤ 20500*d := by
  have p := sum_pre hd
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i)] at p
  rw [← Finset.mul_sum]
  linarith [pow_cut_lt hd]

private theorem assemble (n D : ℕ) [NeZero n] (hD : 0 < D) (ln : 0 ≤ Real.log n)
    (alg : ∀ s : ℝ, 0<s → s≤1 → ∃ R Q : ℕ,
      Nonempty (FareyStageFinite.Stage n s R Q) ∧ (R:ℝ) ≤ 2050/s ∧
        (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*Real.log n/s^2)) :
    Available n D (16400*(D:ℝ)^2) (196800*n*Real.log n*(D:ℝ)^4) := by
  let J := cut (D*D)
  let I := Fin (J+1)
  choose R Q st hr hq using (fun i : I =>
    alg (width i) (width_pos i) (width_le_one i))
  let S (i : I) := (st i).some
  let μ := Measure.pi (fun i => (S i).law)
  let P : Protocol n := {Tape := Tape S, law := μ, ask := ask D S, halt := halt D S, out := out D S}
  refine ⟨P,?_⟩
  intro A hA
  refine ⟨batches D S A, halt_iff D S A, ?_, ?_, ?_⟩
  · intro z
    constructor
    · calc
        ((batches D S A z : ℕ) : ℝ) ≤ ((∑ i, R i : ℕ) : ℝ) :=
          Nat.cast_le.mpr (batches_le D S A z)
        _ ≤ 8*2050*(D*D:ℕ) := round_budget (Nat.mul_pos hD hD) (by norm_num) R hr
        _ = _ := by push_cast; ring
    · calc
        (queryCount (observe (ask D S) (batches D S A z) A z) : ℝ) ≤
            ((∑ i, Q i : ℕ) : ℝ) := Nat.cast_le.mpr (paid_le D S A hA z)
        _ ≤ 32*(6150*n*Real.log n)*((D*D:ℕ):ℝ)^2 :=
          query_budget (Nat.mul_pos hD hD) (mul_nonneg (by positivity) ln) Q
            (fun i => (hq i).trans (min_le_right _ _))
        _ = _ := by push_cast; ring
  · intro promised
    exact success_bounded D S A hA promised (Fin.last J) (gap_at_last hD)
  · intro q a qpos qle rep
    let c : I := ⟨cut (q*D),Nat.lt_succ_of_le (qD_cut_le qle)⟩
    have step (i : I) (z : (S i).Ω) : ((stage D (S i) z).rounds : ℝ) ≤ 2050*2^(i:ℕ) := by
      exact le_trans (hr i) (by simp [width])
    have cert (i : I) (hi : c ≤ i) (z : (S i).Ω) (hz : z ∈ good (S i) A) :
        ((stage D (S i) z).cert (FareyStageRun.localRun (stage D (S i) z) (board A))).isSome =
          true := by
      rw [cert_at D (S i) A hA qpos qle rep (width_lt_qD qpos hD hi) z hz]
      rfl
    have E := FareyStageExpectation.expected_wait (fun i : I => (S i).law)
      (fun i z => stage D (S i) z) (board A) c 2050 (by norm_num) step
      (fun i => good (S i) A) (fun i _ => good_prob (S i) A hA) cert
    have bound := E.trans (geometric_charge (q*D) (Nat.mul_pos qpos hD))
    dsimp only [P,μ,program,batches] at ⊢
    simpa only [Nat.cast_mul,mul_assoc] using bound

/-- All denominator caps share one dimension threshold. The algorithm knows
D, and its expected batches track any actual denominator q on that input. -/
theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0<D → ∀ [NeZero n],
      Available n D (16400*(D:ℝ)^2) (196800*n*Real.log n*(D:ℝ)^4) := by
  have hx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [FareyStageFinite.uniform,hx.eventually_ge_atTop 0] with n alg hn
  intro D hd nz
  apply assemble n D hd hn
  intro s hs hs1
  obtain ⟨R,Q,S,hr,hq⟩ := alg s hs hs1
  exact ⟨R,Q,S,hr,hq⟩

/-- The same per-input expected-batch guarantee fits every fixed coefficient
in the strict query budget, uniformly over the allowed denominator caps. -/
theorem strict (C : ℝ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0<D →
      (D:ℝ)^2 ≤ Real.log n / Real.log (Real.log n) → ∀ [NeZero n],
      Available n D (16400*(D:ℝ)^2) (C*n*(Real.log n)^3) := by
  filter_upwards [uniform,eventually_strict_budget 196800 C hC] with n h hc
  intro D hd hscale nz
  obtain ⟨P,run⟩ := h D hd
  refine ⟨P,?_⟩
  intro A hA
  obtain ⟨t,stop,cap,correct,cost⟩ := run A hA
  exact ⟨t,stop,fun z => ⟨(cap z).1,(cap z).2.trans (hc D hscale)⟩,correct,cost⟩

#print axioms uniform
#print axioms strict
end
end Paper01.FareyPerInputUpper
