import FrontRoundRandom
import FrontPrivatePath
import FrontHistPolicy

/-! The law of a threshold trial on its actual, input-independent private tape.
At a fixed history the second coordinate is independent of the first probe,
although its prescribed pair of distributions depends on the observed cells. -/
namespace Paper01.FrontHistRandom

open Finset MeasureTheory Upper Upper.IntervalSolver FrontHistory FrontHistLocal
open FrontHistPolicy FrontPrivatePath FrontRoundRandom FrontProbeRandom
open BinaryReduction.FrontTwoBatch
noncomputable section
instance : Inhabited Seeds := ⟨(0,0)⟩
variable {n d l k : ℕ} [NeZero n] (P : Params d k)

def Covers (A : Board n) (t : ℕ) (v : ℝ) (h : Hist n) (Ds Dl δ : ℝ)
    (p : Probe n d l) : Prop :=
  CoverOK (mat A) (FrontCenterSampling.smoothMix (Xcenter h t (v+P.e)))
    (FrontCenterSampling.smoothMix (Ycenter h t (v-P.e))) Ds Dl δ p

def Accurate (A : Board n) (δ : ℝ) (p : Probe n d l) (e : Emp n k) : Prop :=
  let xy := strategies p (surrogate p A) P.bs P.bl P.hsmall P.hs P.hl
  EmpOK (mat A) xy.1 xy.2 δ e

def atom (l : ℕ) (A : Board n) (v : ℝ) (t : ℕ) (h : Hist n) : Seeds → Probe n d l × Emp n k :=
  draw (fun u => sampleProbe P l u t v h) (fun p u => sampleEmp P u p A)

def next (A : Board n) (t : ℕ) (h : Hist n) (a : Probe n d l × Emp n k) : Hist n :=
  record P A t h a.2

theorem atom_fiber (l : ℕ) (A : Board n) (v : ℝ) (t : ℕ) (h : Hist n)
    (a : Probe n d l × Emp n k) : MeasurableSet {z | atom P l A v t h z = a} := by
  apply draw_fiber
  · exact probe_fiber d l _ _
  · exact fun p => emp_fiber k _ _

theorem forward_eq (l : ℕ) (A : Board n) (z : Seed) (v : ℝ) (t : ℕ) :
    forward (S:=fun _ => Probe n d l × Emp n k) (atom P l A v) (next P A) (empty n) z t =
      history P l A z v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change record P A t _ (sampleEmp P (z t).2 (sampleProbe P l (z t).1 t v _) A) = _
    rw [ih]
    rfl

theorem history_measurable (l : ℕ) (A : Board n) (v : ℝ) (T : ℕ) (win : Hist n → Prop) :
    MeasurableSet {z : Fin T → Seeds | win (history P l A (tapeAt z) v T)} := by
  simpa only [forward_eq] using
    FrontPrivatePath.event_measurable (S:=fun _=>Probe n d l × Emp n k)
      (atom P l A v) (next P A) (atom_fiber P l A v) (empty n) T T win

theorem history_finite (l : ℕ) (A : Board n) (v : ℝ) (T : ℕ) :
    (Set.range (fun z : Fin T → Seeds => history P l A (tapeAt z) v T)).Finite := by
  simpa only [forward_eq] using
    FrontPrivatePath.finite_range (S:=fun _=>Probe n d l × Emp n k)
      (atom P l A v) (next P A) (empty n) T T

theorem history_success (A : Board n) (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1)
    (v Ds Dl δ ξ : ℝ) (hs : 0<Ds) (hl : 0<Dl) (hδ : 0<δ) (hξ : 0<ξ) (hξ' : ξ<1)
    (hd : d=ColumnSampling.sampleSize n n Ds δ ξ) (hlc : l=ColumnSampling.sampleSize n n Dl δ ξ)
    (hk : k=DrawCounts.empiricalDraws n δ ξ) (T : ℕ) (inv : ℕ → Hist n → Prop)
    (win : Hist n → Prop)
    (step : ∀ t<T, ∀ h, inv t h → ∀ (p : Probe n d l) (e : Emp n k),
      Covers P A t v h Ds Dl δ p → Accurate P A δ p e → inv (t+1) (record P A t h e))
    (finish : ∀ h, inv T h → win h) (start : inv 0 (empty n)) :
    1-(T:ℝ)*(6*ξ) ≤ (Measure.pi (fun _ : Fin T => seedLaw)).real
        {z | win (history P l A (tapeAt z) v T)} := by
  subst d l k
  let d := ColumnSampling.sampleSize n n Ds δ ξ
  let l := ColumnSampling.sampleSize n n Dl δ ξ
  let k := DrawCounts.empiricalDraws n δ ξ
  let ok := fun t h (a : Probe n d l × Emp n k) =>
    Covers P A t v h Ds Dl δ a.1 ∧ Accurate P A δ a.1 a.2
  have fail (t : ℕ) (h : Hist n) :
      seedLaw.real {z | ¬ok t h (atom P l A v t h z)} ≤ 6*ξ := by
    apply (round_failure (fun u => sampleProbe P l u t v h) (fun p u => sampleEmp P u p A)
      (probe_fiber d l _ _) (Covers P A t v h Ds Dl δ) (Accurate P A δ)
      (probe_bad (mat A) unit _ _ Ds Dl δ ξ hs hl hδ hξ)
      (fun p => emp_bad (mat A) unit _ _ δ ξ hδ hξ hξ')).trans
    linarith
  have result := run_success seedLaw (atom P l A v) (next P A) (atom_fiber P l A v)
    ok inv win T (fun _ => 6*ξ) (fun _ _ => by positivity)
    (fun t _ h _ => fail t h)
    (fun t ht h hh a ha => step t ht h hh a.1 a.2 ha.1 ha.2)
    finish (empty n) start
  simpa only [run_eq_forward, forward_eq, sum_const, card_range, nsmul_eq_mul] using result

#print axioms history_success
#print axioms history_measurable
end
end Paper01.FrontHistRandom
