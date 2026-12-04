import CurveFullTable
import CurveJointEvent

/-! The joint value-and-saddle output from a single binary MW transcript,
in the original query model at the classical payoff budget. -/
namespace Paper01.CurveJoint
open Filter MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
open scoped Classical
noncomputable section

theorem finite (n : ℕ) [NeZero n] (s η : ℝ) (hs : 0<s) (hs1 : s≤1) (hη : η=s/8)
    (B k d : ℕ) (hB : 0<B) (hk : 0<k) (hd : 0<d)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    Available n s (2*B) (B*((k*d)^2+2*n*k)) := by
  have he : 0 ≤ η := by rw [hη]; positivity
  let μ := TightProbability.outerLaw (B*k) d
  let K (z : TightProbability.Tape (B*k) d) :=
    TightImplemented.kernel n η he k d (FrontPrivatePath.tapeAt z)
  let ask (z : TightProbability.Tape (B*k) d) := TightCross.rule (K z)
  let out (z : TightProbability.Tape (B*k) d) (tr : Transcript (Cell n) ℚ) :=
    publicOutput (TightCross.readout (K z) B tr)
  let win (b : TightMW.Board n) (z : TightProbability.Tape (B*k) d) :=
    CurveJointEvent.certified b s η he k d B z
  have cert (b : TightMW.Board n) :
      MeasurableSet {z | win b z} ∧ (2/3:ℝ) ≤ μ.real {z | win b z} :=
    CurveJointEvent.actual_success b hs hs1 hη he hk B (Nat.mul_pos hB hk) ht hp
  apply of_private_rule μ s (2*B) (B*((k*d)^2+2*n*k)) ask out win
    (fun b => (cert b).1) (fun b => (cert b).2)
  · intro A _ z
    have ha := TightImplemented.actual (fun p => A p.1 p.2) η he k d hd
      (FrontPrivatePath.tapeAt z) B
    simpa only [sq, observe, ask, K] using ha.2.1.trans (min_le_right _ _)
  · intro A hA z hz
    let tr := observe ask (2*B) A z
    let b := TightActualBinary.bits A
    let h := TightOuter.outer b η he k d (FrontPrivatePath.tapeAt z) B
    have bit_eq : TightBlock.bitBoard (fun p => A p.1 p.2) = b := by
      funext i j
      by_cases hij : A i j = 1 <;> simp [TightBlock.bitBoard, b, TightActualBinary.bits, hij]
    have observed : TightCross.readout (K z) B tr = TightState.fromHist b h := by
      simpa only [tr, observe, ask, K, h, bit_eq] using
        (TightImplemented.actual (fun p => A p.1 p.2) η he k d hd (FrontPrivatePath.tapeAt z) B).2.2
    change Good A s .both (publicOutput (TightCross.readout (K z) B tr))
    rw [observed]
    exact public_correct A hA s _ hz.1 hz.2

abbrev ExistsRun (n : ℕ) (s : ℝ) (R Q : ℕ) : Prop := ∀ [NeZero n], Available n s R Q

theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∃ R Q : ℕ, ExistsRun n s R Q ∧ (R:ℝ) ≤ 2050/s ∧
        (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*Real.log n/s^2) := by
  apply TightValueBounds.assemble ExistsRun
  · intro n _ s hs _
    exact ⟨Unit, inferInstance, Measure.dirac (), inferInstance, full_table _ _ _ hs⟩
  · intro n hn hx s hs hs1 _
    obtain ⟨hk,hB,_,_,horizon⟩ := TightGeneralParams.finite hn hx hs hs1
    obtain ⟨hd,tail⟩ := TightGeometric.tail_actual hn hx hs hs1
    exact finite n s (s/8) hs hs1 rfl (TightGeneralParams.blocks s)
      (TightGeneralParams.width n s) (TightGeneralParams.draws n s) hB hk hd horizon tail

theorem inverse_log :
    ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ, ExistsRun n (1 / Real.log n) R Q ∧
      (R:ℝ) ≤ 2050*Real.log n ∧
      (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*(Real.log n)^3) := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform, lim.eventually_ge_atTop (1:ℝ)] with n alg hx
  change 1 ≤ Real.log (n:ℝ) at hx
  have hpos : 0 < Real.log (n:ℝ) := by linarith
  have hs : 1/Real.log (n:ℝ) ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  obtain ⟨R,Q,h,hr,hq⟩ := alg _ (one_div_pos.mpr hpos) hs
  have e : 6150*(n:ℝ)*Real.log n/(1/Real.log n)^2 =
      6150*n*(Real.log n)^3 := by
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    ring
  rw [e] at hq
  exact ⟨R,Q,h,by simpa using hr,hq⟩

#print axioms finite
#print axioms uniform
#print axioms inverse_log
end
end Paper01.CurveJoint
