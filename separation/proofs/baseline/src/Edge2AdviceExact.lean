import Edge2AdvicePromise
import E3Main

namespace Edge2.Advice
open Finset MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm
noncomputable section
universe u
variable {n K : ℕ} {p : Public n K}
def publicMix (p : Public n K) (hK : 0<K) : Mix (Fin n) :=
  ⟨send p.row (avg K),sendDist _ (avgDist hK)⟩

/-- The same row distribution is optimal for the entire promised family,
and every column pays the value against it. -/
theorem exactRow (hK : 0<K) {A : MatrixInput n} (h : Promised p A) (j : Fin n) :
    Paper01.Upper.IntervalSolver.mean (publicMix p hK) (fun i => RealBoard A i j) =
      gameValue (RealBoard A) := by
  change E (send p.row (avg K)) (fun i => RealBoard A i j) = _
  rw [sendE,h.2.2]
  simp only [fun c => h.2.1 c j,E,avg,← mul_sum,uniqueFlag',mul_one]
theorem optimalRow (hK : 0<K) {A : MatrixInput n} (h : Promised p A) :
    lower (RealBoard A) (publicMix p hK) (gameValue (RealBoard A)) :=
  fun j => (exactRow hK h j).ge
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {x Q : ℝ}

/-- Stopping may fail on an input-dependent null set. Nothing is required
on any input outside D. -/
def Almost (D : MatrixInput n → Prop) (μ : Measure Ω) (x Q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n))
    (Y : MatrixInput n → Ω → Mix (Fin n)) (C : MatrixInput n → Ω → ℝ)
    (W : MatrixInput n → Set Ω),
    ∀ A : MatrixInput n, D A →
    (∀ᵐ w ∂μ, ∃ t, ∀ k, t ≤ k → out w (observe ask k A w) = Y A w ∧
      ((addresses (observe ask k A w)).card:ℝ) = C A w) ∧
    MeasurableSet (W A) ∧ (2/3:ℝ) ≤ μ.real (W A) ∧
    (∀ w ∈ W A, Secure x A (Y A w)) ∧
    Integrable (C A) μ ∧ (∫ w, C A w ∂μ) ≤ Q

/-- Matrix inputs are rational, hence countable. Replace the exceptional
tapes by one fixed good tape before invoking the all-tape theorem. -/
theorem repair [IsProbabilityMeasure μ] {D : MatrixInput n → Prop} (alg : Almost D μ x Q) :
    ∃ (ask : Ω → Rule (Cell n) ℚ)
      (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n))
      (Y : MatrixInput n → Ω → Mix (Fin n)) (C : MatrixInput n → Ω → ℝ)
      (W : MatrixInput n → Set Ω),
      ∀ A : MatrixInput n, D A →
      (∀ w, ∃ t, ∀ k, t ≤ k → out w (observe ask k A w) = Y A w ∧
        ((addresses (observe ask k A w)).card:ℝ) = C A w) ∧
      MeasurableSet (W A) ∧ (2/3:ℝ) ≤ μ.real (W A) ∧
      (∀ w ∈ W A, Secure x A (Y A w)) ∧
      Integrable (C A) μ ∧ (∫ w, C A w ∂μ) ≤ Q := by
  classical
  obtain ⟨ask,out,Y,C,W,ok⟩ := alg
  let good (w : Ω) := ∀ A, D A → ∃ t, ∀ k, t ≤ k →
    out w (observe ask k A w) = Y A w ∧
      ((addresses (observe ask k A w)).card:ℝ) = C A w
  have almost : ∀ᵐ w ∂μ, good w := by
    unfold good
    apply ae_all_iff.mpr
    intro A
    by_cases d : D A
    · exact (ok A d).1.mono (fun _ h _ => h)
    exact Filter.Eventually.of_forall (fun _ h => False.elim (d h))
  obtain ⟨w0,hw0⟩ := almost.exists
  obtain ⟨S,sub,meas,null⟩ := exists_measurable_superset_of_null (ae_iff.mp almost)
  have clean : ∀ᵐ w ∂μ, w ∉ S := by simpa [ae_iff]
  let r := fun w => if w ∈ S then w0 else w
  have hg (w) : good (r w) := by
    unfold r
    split
    · exact hw0
    · rename_i h;exact by_contra fun no => h (sub no)
  refine ⟨fun w => ask (r w),fun w => out (r w),fun A w => Y A (r w),
    fun A w => C A (r w),fun A => W A ∩ Sᶜ,?_⟩
  intro A d
  obtain ⟨_,hm,hp,hc,hi,hq⟩ := ok A d
  have eq : C A =ᵐ[μ] (fun w => C A (r w)) := clean.mono fun w h => by simp [r,h]
  have we : W A =ᵐ[μ] (W A ∩ Sᶜ : Set Ω) := clean.mono fun w h => by
    change (w ∈ W A) = (w ∈ W A ∩ Sᶜ)
    simp [h]
  refine ⟨fun w => hg w A d,hm.inter meas.compl,?_,?_,hi.congr eq,?_⟩
  · rwa [measureReal_congr we] at hp
  · intro w hw
    have h : w ∉ S := hw.2
    simpa only [r,if_neg h] using hc w hw.1
  · rwa [integral_congr_ae eq] at hq
theorem toSolver [IsProbabilityMeasure μ] (alg : Almost (Promised p) μ x Q) :
    Solver p μ x Q := repair alg
theorem toColumn [IsProbabilityMeasure μ] (alg : Almost (n:=n) NearModel.Binary μ x Q) :
    RangeProof.HaltingColumn n μ x Q := repair alg
#print axioms optimalRow
#print axioms toSolver
#print axioms toColumn
end
end Edge2.Advice