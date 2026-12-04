import DensePrefix
import DenseLocalLaw
import DrawApplications

/-! The conditional probability law of the three lists actually written into
a dense-stage tape. The first law uses only the known rows. The two later
laws use the saddle of the matrix with the freshly read columns filled in.
On halted states the normalized fallbacks pad the run. -/
namespace Paper01.Upper.DenseStateKernel
open Finset DenseStage DensePrefix IntervalSolver
open scoped Classical BigOperators
noncomputable section

variable {n N k : ℕ} [NeZero n]

/-- Total conversion, so the transition is also a probability law on
states whose restricted game has already terminated. -/
def asMix (f : Fin n → ℝ) : Mix (Fin n) :=
  if h : f ∈ stdSimplex ℝ (Fin n) then ⟨f,h⟩ else
    ⟨Paper01.RowSampling.uniformWeight (Fin n), fun _ => by
        unfold Paper01.RowSampling.uniformWeight; positivity,
      Paper01.RowSampling.uniform_total⟩

theorem asMix_eq {f : Fin n → ℝ} (h : f ∈ stdSimplex ℝ (Fin n)) :
    (asMix f).val = f := by simp [asMix, h]

def rawPrior (A : Matrix n) (B : Set (Fin n)) (v : ℝ) (L : ℕ) : Fin n → ℝ :=
  fun j => (Paper01.DensePotential.selectCenter L (RestrictedSolve.feasible A B v) j + 1/(n:ℝ))/2

def firstLaw (A : Matrix n) (B : Set (Fin n)) (v : ℝ) (L : ℕ) : Mix (Fin n) :=
  asMix (rawPrior A B v L)

def solver (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (w : Fin N → Fin n) :
    RestrictedSolve.Result (Fin n) (Fin n) :=
  (RestrictedSolve.pick (DenseTransfer.filled A B (Set.range w))
    (RestrictedSolve.feasible A B (v+δ))).getD ⟨fun _ => 0, fun _ => 0, 0⟩

def rows (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (w : Fin N → Fin n) : Mix (Fin n) :=
  asMix (solver A B v δ w).rows

def cols (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (w : Fin N → Fin n) : Mix (Fin n) :=
  asMix (solver A B v δ w).columns

/-- B is the visible row set obtained from the current tape history. Once B
is given, no earlier tape entries are needed by this conditional law. -/
def weight (A : Matrix n) (B : Set (Fin n)) (_tape : Tape n N k) (v δ : ℝ)
    (L _m _t : ℕ) (a : Atom n N k) : ℝ :=
  Paper01.DenseLocalLaw.weight (firstLaw A B v L).val (rows A B v δ) (cols A B v δ) a

theorem weight_nonneg (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ)
    (L m t : ℕ) (a : Atom n N k) : 0 ≤ weight A B tape v δ L m t a :=
  Paper01.DenseLocalLaw.weight_nonneg _ (firstLaw A B v L).property.1 _ _ a

theorem weight_total (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ)
    (L m t : ℕ) : ∑ a, weight A B tape v δ L m t a = 1 :=
  Paper01.DenseLocalLaw.weight_total _ (firstLaw A B v L).property.2 _ _

theorem prior_eq (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L t : ℕ)
    (ne : (RestrictedSolve.feasible A B v).Nonempty) :
    (firstLaw A B v L).val = rawPrior A B v L := by
  apply asMix_eq
  let c := Paper01.DensePotential.selectCenter L (RestrictedSolve.feasible A B v)
  have hc : c ∈ stdSimplex ℝ (Fin n) := (local_center A B tape v δ L t ne).1.1
  change (∀ j, 0 ≤ (c j + 1/(n:ℝ))/2) ∧ (∑ j, (c j + 1/(n:ℝ))/2) = 1
  refine ⟨fun j => div_nonneg (add_nonneg (hc.1 j) (by positivity)) (by norm_num), ?_⟩
  rw [← sum_div, sum_add_distrib, hc.2]
  simp [Fintype.card_fin, NeZero.ne n]

theorem solver_valid (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (hδ : 0 ≤ δ)
    (ne : (RestrictedSolve.feasible A B v).Nonempty) (w : Fin N → Fin n) :
    RestrictedSolve.Valid (DenseTransfer.filled A B (Set.range w))
      (RestrictedSolve.feasible A B (v+δ)) (solver A B v δ w) := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨r,hr,h⟩ := RestrictedSolve.pick_local A B (Set.range w) hδ hp
  simpa only [solver, hr, Option.getD_some] using h

/-- The first law is determined solely by the old fully observed rows. -/
theorem firstLaw_agrees (A A' : Matrix n) (B : Set (Fin n)) (v : ℝ) (L : ℕ)
    (agree : ∀ i ∈ B, A i = A' i) : firstLaw A B v L = firstLaw A' B v L := by
  have eqY : RestrictedSolve.feasible A B v = RestrictedSolve.feasible A' B v := by
    ext z
    constructor
    · intro h
      exact ⟨h.1, fun i hi => (agree i hi) ▸ h.2 i hi⟩
    · intro h
      exact ⟨h.1, fun i hi => (agree i hi).symm ▸ h.2 i hi⟩
  unfold firstLaw
  apply congrArg asMix
  funext j
  exact congrArg (fun Y => (Paper01.DensePotential.selectCenter L Y j + 1/(n:ℝ))/2) eqY

omit [NeZero n] in
/-- The later laws additionally use the just-observed column sample. -/
theorem solver_agrees (A A' : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (w : Fin N → Fin n)
    (agree : ∀ i j, i∈B ∨ j∈Set.range w → A i j = A' i j) :
    solver A B v δ w = solver A' B v δ w := by
  simp only [solver, RestrictedSolve.pick_agrees B (Set.range w) (v+δ) agree]

theorem good_iff (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ)
    (L m t : ℕ) (a : Atom n N k) (hδ : 0 ≤ δ) (ne : (RestrictedSolve.feasible A B v).Nonempty) :
    SampleGood A B (write t tape a) v δ L m t ↔
      Paper01.DenseLocalLaw.RoundGood (Nat.succ_pos k) A B (firstLaw A B v L).val ((2:ℝ)^m) δ
        (rows A B v δ) (cols A B v δ) a.1 a.2 := by
  have hr := solver_valid A B v δ hδ ne a.1
  have hx : (rows A B v δ a.1).val = (solver A B v δ a.1).rows := asMix_eq hr.2.1
  have hy : (cols A B v δ a.1).val = (solver A B v δ a.1).columns := asMix_eq hr.1.1
  have hp : (firstLaw A B v L).val = (fun j =>
      (Paper01.DensePotential.selectCenter L (RestrictedSolve.feasible A B v) j + 1/(n:ℝ))/2) :=
    prior_eq A B tape v δ L t ne
  simp only [Paper01.DenseLocalLaw.RoundGood, Paper01.EmpiricalStep.Accurate, IntervalSolver.mean,
    hx, hy, hp, ← Paper01.ColumnSampling.covers_iff_transfer]
  constructor
  · rintro ⟨hc,he,hm⟩
    exact ⟨by simpa only [localData, write_covered_self] using hc,
      by simpa only [localData, write_covered_self, write_dualRows_self, solver, DenseTransfer.dot] using he,
      by simpa only [localData, write_covered_self, write_estimatedCols_self, solver, DenseTransfer.dot] using hm⟩
  · rintro ⟨hc,he,hm⟩
    exact ⟨by simpa only [localData, write_covered_self] using hc,
      by simpa only [localData, write_covered_self, write_dualRows_self, solver, DenseTransfer.dot] using he,
      by simpa only [localData, write_covered_self, write_estimatedCols_self, solver, DenseTransfer.dot] using hm⟩

theorem failure_of_cover (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (B : Set (Fin n)) (tape : Tape n N k) (v δ ξ : ℝ) (L m t : ℕ)
    (hδ : 0 < δ) (hξ : 0 < ξ) (ne : (RestrictedSolve.feasible A B v).Nonempty)
    (cover : Paper01.ColumnSampling.failureMass N (firstLaw A B v L).val
      (fun w => DenseTransfer.ColumnCover A (Set.range w) (fun j => (2:ℝ)^m*(firstLaw A B v L).val j) δ) ≤ ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2) :
    ∑ a ∈ univ.filter (fun a => ¬ SampleGood A B (write t tape a) v δ L m t),
      weight A B tape v δ L m t a ≤ 3*ξ := by
  simp only [good_iff A B tape v δ L m t _ hδ.le ne, weight]
  apply Paper01.DenseLocalLaw.flat_failure_of_cover A hA B (firstLaw A B v L).val
    (firstLaw A B v L).property.1 (firstLaw A B v L).property.2 ((2:ℝ)^m) δ ξ hδ hξ
    (Nat.succ_pos k) cover (rows A B v δ) (cols A B v δ)
  all_goals simpa only [Fintype.card_fin] using budget

theorem failure_le (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (B : Set (Fin n)) (tape : Tape n N k) (v δ ξ : ℝ) (L m t : ℕ)
    (hδ : 0 < δ) (hξ : 0 < ξ) (ne : (RestrictedSolve.feasible A B v).Nonempty)
    (hN : N = Paper01.ColumnSampling.sampleSize n n ((2:ℝ)^m) δ ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2) :
    ∑ a ∈ univ.filter (fun a => ¬ SampleGood A B (write t tape a) v δ L m t),
      weight A B tape v δ L m t a ≤ 3*ξ := by
  apply failure_of_cover A hA B tape v δ ξ L m t hδ hξ ne _ budget
  rw [hN]
  let s (d : ℕ) := Paper01.ColumnSampling.failureMass
    (Paper01.ColumnSampling.sampleSize d d ((2:ℝ)^m) δ ξ) (firstLaw A B v L).val
    (fun w => DenseTransfer.ColumnCover A (Set.range w) (fun j => (2:ℝ)^m*(firstLaw A B v L).val j) δ)
  change s n ≤ ξ
  calc
    s n = s (Fintype.card (Fin n)) := congrArg s (Fintype.card_fin n).symm
    _ ≤ ξ := Paper01.ColumnSampling.transfer_cover_failure A hA
      (firstLaw A B v L).val (firstLaw A B v L).property.1 (firstLaw A B v L).property.2
      ((2:ℝ)^m) δ ξ (by positivity) hδ hξ

/-- Uses the exact integer number of first-column draws used by the cost
schedule. The other two draw lists just need the displayed Hoeffding budget. -/
theorem failure_le_draws (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (B : Set (Fin n)) (tape : Tape n N k) (v δ ξ : ℝ) (L m t : ℕ)
    (hδ : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1) (ne : (RestrictedSolve.feasible A B v).Nonempty)
    (hN : N = Paper01.DrawCounts.columnDraws n (Paper01.DrawCounts.netSize n δ) ((2:ℝ)^m) δ ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2) :
    ∑ a ∈ univ.filter (fun a => ¬ SampleGood A B (write t tape a) v δ L m t),
      weight A B tape v δ L m t a ≤ 3*ξ := by
  apply failure_of_cover A hA B tape v δ ξ L m t hδ hξ ne _ budget
  rw [hN]
  simpa only [← Paper01.ColumnSampling.covers_iff_transfer] using
    Paper01.DrawApplications.columns A hA (firstLaw A B v L).val
      (firstLaw A B v L).property.1 (firstLaw A B v L).property.2 (D := (2:ℝ)^m)
      (by positivity) hδ hξ hξ'

#print axioms failure_le_draws
#print axioms failure_le
end
end Paper01.Upper.DenseStateKernel




