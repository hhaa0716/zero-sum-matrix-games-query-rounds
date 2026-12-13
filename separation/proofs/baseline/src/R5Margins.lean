import R5Outer
import WindowUpper

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}


variable [NeZero n]
open BinaryReduction

theorem single_margin (D : InputClass) (t : Task) (hs : 0<s) (hs1 : s<1) {g : ℝ} (hg : 0<g) :
    Path n D t s (2*⌈(1+g)/s⌉₊+1) (426240*n*log (2*(n:ℝ))/((min g 1)^2*s^2)) := by
  let R := 2*⌈(1+g)/s⌉₊+1
  obtain ⟨Ω,fin,inh,ask,report,cert⟩ := ScannerWholeBridge.at_dimension
    (Paper01.SingleLog.ScannerMain.classical_all_margins n hs hs1.le hg)
  let : Fintype Ω := fin
  let : Nonempty Ω := inh
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let μ := (PMF.uniformOfFintype Ω).toMeasure
  refine ⟨Ω,⊤,μ,inferInstance,ask,fun w tr => ScannerWholeBridge.project (report w tr) t,
    fun _ _ _ => trivial,fun _ _ => trivial,?_⟩
  intro A hA
  obtain ⟨hard,all⟩ := cert D A hA
  refine ⟨measurable_of_finite _,?_,(all t).mwin,(all t).win⟩
  intro w
  exact (Nat.cast_le.mpr (Unified.card_le (observe ask R A w))).trans (hard w).2

def highPrice (C : ℝ) (n : ℕ) (s : ℝ) := C*(1/s^2)*log n*log (log n)

omit [NeZero n] in
theorem sharp_upper {ε : ℝ} (ep : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (t : Task) (s C : ℝ),
      1 ≤ C → 0<s → s≤η → ∃ R, Path n D t s R (n*highPrice C n s) ∧ (R:ℝ)*s ≤ 2+ε := by
  let g := min (ε/8) (1/4)
  have gp : 0<g := by unfold g; positivity
  have gl : g≤1/4 := min_le_right ..
  have ge : g≤ε/8 := min_le_left ..
  have x : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨g,gp,?_⟩
  filter_upwards [ready_event,(tendsto_log_atTop.comp x).eventually
    (eventually_ge_atTop (1000000/g^2))] with n r he
  intro nz D t s C hC hs h
  have hp : 1 ≤ log (n:ℝ) := by linarith [r.1]
  have np : 0<(n:ℝ) := by linarith [r.2.1]
  refine ⟨_,(single_margin D t hs (by linarith) gp).mono ?_,?_⟩
  · have up : log (2*(n:ℝ)) ≤ 2*log n := by
      rw [log_mul (by norm_num) np.ne']
      linarith [log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
    have es : 1000000 ≤ log (log n)*g^2 := (div_le_iff₀ (by positivity)).mp he
    have bound : 1000000 ≤ C*(log (log n)*g^2) :=
      es.trans (le_mul_of_one_le_left (by linarith) hC)
    unfold highPrice
    rw [min_eq_left (by linarith : g≤1)]
    rw [mul_comm (2:ℝ) (n:ℝ)] at up
    field_simp
    linarith only [mul_le_mul_of_nonneg_right bound (by linarith : 0≤log (n:ℝ)),up,hp]
  · have e := Nat.ceil_lt_add_one (by positivity : 0≤(1+g)/s)
    rw [div_add_one hs.ne',lt_div_iff₀ hs] at e
    push_cast
    linarith only [e,h,ge,ep]

#print axioms single_margin
#print axioms sharp_upper

end
end RoundBudget

