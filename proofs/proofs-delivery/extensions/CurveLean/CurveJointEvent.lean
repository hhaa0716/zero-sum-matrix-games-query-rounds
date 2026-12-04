import TightProbability
import TightImplemented

/-! Count the histories in which the implemented midpoint and both empirical
strategies are simultaneously correct. The actual block simulation is coupled
to this stronger terminal event before tape compression. -/
namespace Paper01.CurveJointEvent
open TightMW TightMWReadout Upper.IntervalSolver MeasureTheory FrontPrivatePath
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def good (A : Board n) (s : ℝ) (h : Hist n) : Prop :=
  let p := TightImplemented.report (TightState.fromHist A h)
  |p.1 - gameValue (board A)| ≤ s/2 ∧ fullGap (board A) p.2.1 p.2.2 ≤ s

instance (A : Board n) (s : ℝ) : DecidablePred (good A s) := fun _ => Classical.propDecidable _

theorem ideal (A : Board n) {s η : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hη : η = s/8) (T : ℕ) (hT : 0<T)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ (T:ℝ)) :
    11/12 ≤ ev A η T [] (fun h => if good A s h then 1 else 0) := by
  classical
  have he : 0 ≤ η := by rw [hη]; positivity
  have term (h : Hist n) (hlen : h.length = T) (bad : ¬ good A s h) :
      (1+η)^((1+s)*(T:ℝ)) ≤ phi A η h := by
    have large : (1+s)*(T:ℝ) < (rowMax A h:ℝ) + (colMax A h:ℝ) := by
      by_contra! lo
      apply bad
      have hp : 0 < h.length := hlen.symm ▸ hT
      have both := gap_value_correct A h hp s (by simpa only [hlen] using lo)
      unfold good
      rw [TightImplemented.report_fromHist A h hp]
      exact ⟨both.2,both.1⟩
    have expo := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+η by linarith)
      (show (1+s)*(T:ℝ) ≤ ((rowMax A h+colMax A h:ℕ):ℝ) by exact_mod_cast large.le)
    rw [Real.rpow_natCast] at expo
    exact expo.trans (potential_lower A h η he)
  have mean := ev_phi_le A he T []
  rw [phi_empty, mul_comm] at mean
  have prob := TightMWMarkov.bad_mass A hs hs1 hη T ht (fun h => ¬ good A s h) term mean
  have total := TightMWMarkov.ev_add_eq_one_of_length A he
    (fun h => if good A s h then (1:ℝ) else 0)
    (fun h => if ¬good A s h then (1:ℝ) else 0) T [] (by
      intro z _
      by_cases b : good A s z <;> simp [b])
  linarith

def certified (A : Board n) (s η : ℝ) (he : 0≤η) (k d B : ℕ) (u : TightProbability.Tape (B*k) d) :=
  good A s (TightOuter.outer A η he k d (tapeAt u) B)

theorem actual_success (A : Board n) {s η : ℝ} {k d : ℕ} (hs : 0<s) (hs1 : s≤1)
    (hη : η=s/8) (he : 0≤η) (hk : 0<k) (B : ℕ) (hT : 0<B*k)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    MeasurableSet {z | certified A s η he k d B z} ∧
      2/3 ≤ (TightProbability.outerLaw (B*k) d).real {z | certified A s η he k d B z} := by
  have base : 1 ≤ (1+η)^k := one_le_pow₀ (by linarith)
  have nonneg : 0 ≤ 1-1/(1+η)^k := sub_nonneg.mpr ((div_le_one (by positivity)).mpr base)
  let δ := (1-1/(1+η)^k)^d
  have comparison := TightTape.event_bound (TightProbability.pairLaw d) A he
    (show 0 ≤ 2*δ by dsimp only [δ]; positivity) (B*k) (TightFlat.sample A η he k d)
    (good A s)
    (fun t h v => (TightProbability.sample_bound A η he hk t h v).1)
    (fun t _ h _ v => (TightProbability.sample_bound A η he hk t h v).2)
  have same (z : TightProbability.Tape (B*k) d) :
      Upper.VaryingSeed.run (TightFlat.sample A η he k d) TightFlat.appendMove (B*k) 0 [] z =
        TightOuter.outer A η he k d (tapeAt z) B := by
    rw [FrontPrivatePath.run_eq_forward, TightFlat.outer_eq A η he hk]
    rfl
  have eqset : {z : TightProbability.Tape (B*k) d | good A s
        (Upper.VaryingSeed.run (TightFlat.sample A η he k d) (fun _ h v => v::h) (B*k) 0 [] z)} =
      {z | certified A s η he k d B z} := by
    ext z
    change good A s (Upper.VaryingSeed.run (TightFlat.sample A η he k d)
      TightFlat.appendMove (B*k) 0 [] z) ↔ _
    rw [same]
    rfl
  rw [eqset] at comparison
  refine ⟨comparison.1, ?_⟩
  have hi := ideal A hs hs1 hη (B*k) hT ht
  have cmp := comparison.2
  change _ ≤ (TightProbability.outerLaw (B*k) d).real {z | certified A s η he k d B z} at cmp
  change 2*((B*k:ℕ):ℝ)*δ ≤ _ at hp
  linarith only [hi,cmp,hp]

#print axioms ideal
#print axioms actual_success
end
end Paper01.CurveJointEvent
