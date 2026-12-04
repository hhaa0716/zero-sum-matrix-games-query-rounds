import ExceptionBudget
import ExceptionFiniteLaw
import ExceptionMatchEdges
import ExceptionScanOriginal
import ExtensionCheck.ExceptionLimit

/-! Appendix L, exceptional columns. The optimum is the infimum of feasible
worst-input expected first-read fees over all private probability spaces. -/
namespace Paper01.Graph.ExceptionOptimal
open MeasureTheory Paper01.Adaptive
open HiddenSearch.ExceptionGraph HiddenSearch.ExceptionGraph.Original
open ExceptionBudget ExceptionRandomized Finset
open scoped Classical
noncomputable section

theorem feasible_upper {n d b : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty)
    (hd : d < n) (hb : 0 < b) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Feasible d b H p
      (p*n*(d+1+(H.card:ℝ)*(b+1)/(2*b)+1/2)) := by
  classical
  let h := H.card
  have hnz : NeZero h := ⟨(card_pos.mpr hH).ne'⟩
  obtain ⟨candidate, _, _, henum⟩ := public_enumeration H (h := h) rfl
  obtain ⟨reserve, _, hres⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := d+1) (by simpa using hd)
  obtain ⟨asks, outs, _, _, hwin⟩ :=
    ExceptionScanOriginal.randomized_original p hp hp1 hb candidate reserve hres
  let μ := ExceptionFiniteLaw.law h p
  have hμ : IsProbabilityMeasure μ := ExceptionFiniteLaw.isProbability hp hp1
  let edgeOut (w : Tape h) (tr : Transcript (Cell n) Bool) := ExceptionMatchEdges.edgeOutput (outs w tr)
  refine ⟨Tape h, inferInstance, μ, hμ, asks, edgeOut, ?_⟩
  intro G hg
  let A (i j : Fin n) := G (i,j)
  have hh := ExceptionMatchEdges.public_promises hg
  obtain ⟨win, cost⟩ := hwin A hh.1
    ((henum _).2 hh.2.1) hh.2.2
  let trace (w : Tape h) := run (asks w) (fun _ => G) b
  let succeeds (w : Tape h) := ExceptionScanOriginal.Succeeds A (outs w (trace w))
  let good : Set (Tape h) := {w | Maximum G (edgeOut w (trace w))}
  change Integrable (fun w => (paid (trace w) : ℝ)) μ ∧ _ ∧ MeasurableSet good ∧ p ≤ μ.real good
  refine ⟨ExceptionFiniteLaw.integrable hp hp1 _, ?_, MeasurableSet.of_discrete, ?_⟩
  · have hmono := integral_mono (μ:=μ)
      (ExceptionFiniteLaw.integrable hp hp1 (fun w => (paid (trace w) : ℝ)))
      (ExceptionFiniteLaw.integrable hp hp1 (fun w => (queryCount (trace w) : ℝ)))
      (fun w => (Nat.cast_le.mpr (paid_le_queryCount (trace w)) :
        (paid (trace w) : ℝ) ≤ (queryCount (trace w) : ℝ)))
    change (∫ w, (paid (trace w) : ℝ) ∂μ) ≤ _
    calc
      _ ≤ ∫ w, (queryCount (trace w) : ℝ) ∂μ := hmono
      _ = expectation p (fun w => (queryCount (trace w) : ℝ)) :=
        ExceptionFiniteLaw.integral_eq hp hp1 _
      _ ≤ p*(n*((d+1:ℕ) + ((H.card:ℝ)*(b+1)/(2*b)+1/2))) := cost
      _ = _ := by push_cast; ring
  · have hsub : {w | succeeds w} ⊆ good := by
      intro w hw
      exact ExceptionMatchEdges.succeeds_maximum hw
    have he : μ.real {w | succeeds w} = p := by
      rw [show μ = ExceptionFiniteLaw.law h p from rfl, ExceptionFiniteLaw.measureReal_eq hp hp1]
      exact win
    exact he.ge.trans (measureReal_mono hsub)

/-- Finite anchors for the same infimum, on every legal triple of parameters. -/
theorem optimum_bounds {n d b : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty)
    (hd : d < n) (hb : 0 < b) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (b+1:ℝ)/(2*b)*(p*(((n:ℝ)-d)*H.card)-1) ≤ optimum d b H p ∧
    optimum d b H p ≤ p*n*(d+1+(H.card:ℝ)*(b+1)/(2*b)+1/2) := by
  have hup := feasible_upper H hH hd hb hp hp1
  exact ⟨le_csInf ⟨_,hup⟩ (fun _ hg => feasible_lower H hH hd hb hg),
    csInf_le (bounded_below H hH hd hb p) hup⟩

theorem uniform_remainder {n d b : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty)
    (hd : d < n) (hb : 0 < b) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |optimum d b H p / ((n:ℝ)*H.card) - p*((b+1:ℝ)/(2*b))| ≤ ((d:ℝ)+2)/H.card := by
  have hh : (1:ℝ) ≤ H.card := by exact_mod_cast card_pos.mpr hH
  have hn : (H.card:ℝ) ≤ n := by exact_mod_cast (show H.card ≤ n by simpa using card_le_univ H)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨lo,up⟩ := optimum_bounds H hH hd hb hp hp1
  exact ExceptionLimit.finite_error hp hp1 (Nat.cast_nonneg _) hh hn hb' lo up

/-- The candidate-count threshold is uniform in the batch count, side length
and identity of the public candidate columns. -/
theorem appendix_L {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ (n b : ℕ) (H : Finset (Fin n)),
      H₀ ≤ H.card → d < n → 0 < b →
      |optimum d b H p / ((n:ℝ)*H.card) - p*((b+1:ℝ)/(2*b))| < ε := by
  intro ε he
  obtain ⟨K,hK⟩ := ExceptionLimit.uniform_limit d p (Nat.cast_nonneg _) hp hp1 ε he
  refine ⟨K+1,?_⟩
  intro n b H Hbound hdim hb
  have nz : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨lo,up⟩ := optimum_bounds H nz hdim hb hp hp1
  apply hK n H.card b _ _ _ _ lo up
  · exact_mod_cast (show K ≤ H.card by omega)
  · exact_mod_cast (show H.card ≤ n by simpa using card_le_univ H)
  · exact_mod_cast hb

#print axioms feasible_upper
#print axioms uniform_remainder
#print axioms appendix_L
end
end Paper01.Graph.ExceptionOptimal

