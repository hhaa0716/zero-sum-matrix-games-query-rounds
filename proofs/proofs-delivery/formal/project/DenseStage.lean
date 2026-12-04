import DenseRun
import DenseCenters
import RestrictedSolve
import RowSelector
import ZeroErrorSampling
import ColumnSampling

/-! One threshold trial with the actual selected centers and restricted games.
A tape specifies the finite draws along one branch. Their conditional laws use
the previously computed center or constrained saddle. This file proves the
payoff conclusion on successful draws and checks the possible final early exit. -/
namespace Paper01.Upper.DenseStage
open Finset DenseRun
open scoped BigOperators Classical
noncomputable section

structure Tape (n N k : ℕ) where
  covered : ℕ → Fin N → Fin n
  dualRows : ℕ → Fin (k+1) → Fin n
  estimatedCols : ℕ → Fin (k+1) → Fin n

structure Local (n : ℕ) where
  center : Fin n → ℝ
  opt : RestrictedSolve.Result (Fin n) (Fin n)
  emp : Fin n → ℝ
  est : Fin n → ℝ

variable {n N k : ℕ}
abbrev Matrix (n : ℕ) := Fin n → Fin n → ℝ

def localData (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L t : ℕ) : Local n :=
  let C := Set.range (tape.covered t)
  let Y := RestrictedSolve.feasible A B (v+δ)
  let fallback : RestrictedSolve.Result _ _ := ⟨fun _ => 0, fun _ => 0, 0⟩
  let opt := (RestrictedSolve.pick (DenseTransfer.filled A B C) Y).getD fallback
  ⟨Paper01.DensePotential.selectCenter L (RestrictedSolve.feasible A B v), opt,
    (ZeroError.empiricalMix (Nat.succ_pos k) (tape.dualRows t)).val,
    fun i => Paper01.SamplingNet.empirical (A i) (tape.estimatedCols t)⟩

def advance (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L t : ℕ) : Set (Fin n) :=
  let d := localData A B tape v δ L t
  {i | i ∈ B ∨ d.emp i ≠ 0 ∨ v+4*δ < d.est i}

def branchRows (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L : ℕ) :
    ℕ → Set (Fin n)
  | 0 => initial
  | t+1 => advance A (branchRows A initial tape v δ L t) tape v δ L t

def atStep (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L t : ℕ) : Local n :=
  localData A (branchRows A initial tape v δ L t) tape v δ L t

theorem rows_spec (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L t : ℕ) :
    branchRows A initial tape v δ L t = known initial
      (fun u => (atStep A initial tape v δ L u).emp) (fun u => (atStep A initial tape v δ L u).est) v δ t := by
  induction t with
  | zero => ext i; simp [branchRows, known]
  | succ t ih =>
    ext i
    change (i ∈ branchRows A initial tape v δ L t ∨ _ ∨ _) ↔ _
    rw [ih]
    constructor
    · rintro (h | h)
      · exact known_mono (Nat.le_succ t) h
      · exact Or.inr ⟨t,Nat.lt_succ_self _,h⟩
    · rintro (h | ⟨u,hu,h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with h' | rfl
        · exact Or.inl (Or.inr ⟨u,h',h⟩)
        · exact Or.inr h

theorem rows_mono (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L : ℕ) :
    Monotone (branchRows A initial tape v δ L) := by
  apply monotone_nat_of_le_succ
  exact fun t i hi => Or.inl hi

theorem local_center (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L t : ℕ)
    (hne : (RestrictedSolve.feasible A B v).Nonempty) :
    (localData A B tape v δ L t).center ∈ RestrictedSolve.feasible A B v ∧
      ∀ z ∈ RestrictedSolve.feasible A B v, Paper01.DensePotential.potential L
        (localData A B tape v δ L t).center ≤ Paper01.DensePotential.potential L z := by
  classical
  have eqv : RestrictedSolve.feasible A B v = Paper01.DensePotential.feasible A B.toFinset v := by
    ext z
    simp only [RestrictedSolve.feasible, Paper01.DensePotential.feasible, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_toFinset, DenseTransfer.dot, mul_comm]
  change Paper01.DensePotential.selectCenter L (RestrictedSolve.feasible A B v) ∈ _ ∧ _
  simp only [localData, eqv] at hne ⊢
  exact Paper01.DensePotential.selectCenter_spec A B.toFinset L v hne

theorem local_opt [NeZero n] (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L t : ℕ) (hδ : 0≤δ) (hne : (RestrictedSolve.feasible A B v).Nonempty) :
    RestrictedSolve.Valid (DenseTransfer.filled A B (Set.range (tape.covered t)))
      (RestrictedSolve.feasible A B (v+δ)) (localData A B tape v δ L t).opt := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨r,he,hr⟩ := RestrictedSolve.pick_local A B (Set.range (tape.covered t)) hδ hp
  simpa only [localData,he,Option.getD_some] using hr

/-- The predicates of success refer to actual draws, optimal strategies, and
the observed/filled matrix of the current round. -/
structure SampleGood (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m t : ℕ) : Prop where
  cover : Paper01.ColumnSampling.Covers A
    (fun j => ((localData A B tape v δ L t).center j + 1/(n:ℝ))/2) ((2:ℝ)^m) δ (tape.covered t)
  empirical : ∀ j, |DenseTransfer.dot (localData A B tape v δ L t).opt.rows (fun i =>
      DenseTransfer.filled A B (Set.range (tape.covered t)) i j) -
    DenseTransfer.dot (localData A B tape v δ L t).emp (fun i =>
      DenseTransfer.filled A B (Set.range (tape.covered t)) i j)| ≤ δ
  estimate : ∀ i, |(localData A B tape v δ L t).est i -
    DenseTransfer.dot (localData A B tape v δ L t).opt.columns (A i)| ≤ δ

/-- The finite sample list confines all lookups for the row-payoff estimates. -/
theorem localData_agrees (A A' : Matrix n) (B : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L t : ℕ) (eqv : ∀ i j, i∈B ∨ j∈Set.range (tape.covered t) ∨
      j∈Set.range (tape.estimatedCols t) → A i j = A' i j) :
    localData A B tape v δ L t = localData A' B tape v δ L t := by
  have eqpre : ∀ i j, i∈B ∨ j∈Set.range (tape.covered t) → A i j = A' i j := by
    intro i j h
    exact eqv i j (h.imp_right Or.inl)
  have eqY := (RestrictedSolve.observed_problem B (Set.range (tape.covered t)) v eqpre).2
  have eqpick := RestrictedSolve.pick_agrees B (Set.range (tape.covered t)) (v+δ) eqpre
  have eqest : (fun i => Paper01.SamplingNet.empirical (A i) (tape.estimatedCols t)) =
      fun i => Paper01.SamplingNet.empirical (A' i) (tape.estimatedCols t) := by
    funext i
    unfold Paper01.SamplingNet.empirical
    congr 1
    exact sum_congr rfl fun a _ => eqv i _ (Or.inr (Or.inr ⟨a,rfl⟩))
  simp only [localData, eqY, eqpick, eqest]



/-- Exact mixture of the local strategies, calculated solely from the LP
outputs and their reported values. -/
def colAnswer (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L T : ℕ) : Fin n → ℝ :=
  let d := atStep A initial tape v δ L
  InverseMix.denseMix (T:=T) (fun t => (d t).opt.columns) (fun t => (d t).opt.value) v δ

theorem produce_trace [NeZero n] (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m T : ℕ) (hδ : 0≤δ)
    (final_feasible : (RestrictedSolve.feasible A (branchRows A initial tape v δ L T) v).Nonempty)
    (hgood : ∀ t<T, SampleGood A (branchRows A initial tape v δ L t) tape v δ L m t) :
    ∃ r : DenseRun.Trace n T L m A v δ (1/(n:ℝ)), r.strategy = (fun t => (atStep A initial tape v δ L t).opt.columns) ∧
      r.value = (fun t => (atStep A initial tape v δ L t).opt.value) ∧ r.initial = initial ∧
      r.estimate = (fun t => (atStep A initial tape v δ L t).est) := by
  let S := branchRows A initial tape v δ L
  let d := atStep A initial tape v δ L
  have hist (t : ℕ) : S t = known initial (fun u => (d u).emp) (fun u => (d u).est) v δ t :=
    rows_spec .. 
  have ne (t : ℕ) (ht : t ≤ T) : (RestrictedSolve.feasible A (S t) v).Nonempty := by
    obtain ⟨p,hp⟩ := final_feasible
    exact ⟨p,hp.1,fun i hi => hp.2 i (rows_mono A initial tape v δ L ht hi)⟩
  have cen (t : ℕ) (ht : t ≤ T) := local_center A (S t) tape v δ L t (ne t ht)
  have opt (t : ℕ) (ht : t < T) := local_opt A (S t) tape v δ L t hδ (ne t ht.le)
  let r : Trace n T L m A v δ (1/(n:ℝ)) := {
    initial := initial
    columns := fun t => Set.range (tape.covered t)
    center := fun t => (d (min t T)).center
    strategy := fun t => (d t).opt.columns
    dual := fun t => (d t).opt.rows
    empirical := fun t => (d t).emp
    estimate := fun t => (d t).est
    value := fun t => (d t).opt.value
    center_prob := fun t => (cen (min t T) (min_le_right ..)).1.1
    center_feasible := by
      intro t ht
      rw [min_eq_left ht, ← hist]
      exact (cen t ht).1
    center_min := by
      intro t ht
      rw [min_eq_left ht.le, ← hist]
      exact (cen t ht.le).2
    candidate := by
      intro t ht
      rw [← hist]
      exact (opt t ht).1
    primal := by
      intro t ht
      rw [← hist]
      exact (opt t ht).2.2.1
    dual_lower := by
      intro t ht
      rw [← hist]
      exact (opt t ht).2.2.2
    empirical_prob := fun t _ => (ZeroError.empiricalMix (Nat.succ_pos k) (tape.dualRows t)).property
    empirical_accurate := by
      intro t ht
      rw [← hist]
      exact (hgood t ht).empirical
    estimate_accurate := fun t ht => (hgood t ht).estimate
    covered := by
      intro t ht
      rw [min_eq_left ht.le]
      exact (Paper01.ColumnSampling.covers_iff_transfer ..).mp (hgood t ht).cover
  }
  exact ⟨r,rfl,rfl,rfl,rfl⟩

/-- No assumed optimal strategies, potential charges, final payoff bound, or
specialized solver are passed to this threshold theorem. Only the sampled events
and nonemptiness of the last known-row LP remain as premises. -/
theorem feasible_output [NeZero n] (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v e a : ℝ) (he : 0<e) (ha : 0<a) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) :
    let δ := e/16
    let C := 8/a
    let T := ⌈Real.sqrt (2*C/e)⌉₊
    let L := potentialDepth n
    let m := clippingExponent n a
    let S := branchRows A initial tape v δ L
    (RestrictedSolve.feasible A (S T) v).Nonempty →
      (∀ t<T, SampleGood A (S t) tape v δ L m t) →
      let y := colAnswer A initial tape v δ L T
      Prob y ∧ ∀ i, DTdot y (A i) ≤ v+e := by
  intro δ C T L m S ne hgood
  have hn : 1≤n := NeZero.pos n
  obtain ⟨r, hy, hv, _, _⟩ := produce_trace A initial tape v δ L m T (by dsimp [δ]; positivity) ne hgood
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨hT,herr⟩ := InverseMix.single_mark_parameters hC he
  have h4 : 4<m := by have := clippingExponent_min n a; dsimp [m]; omega
  have hgrid : (2:ℝ)⁻¹^L ≤ 1/(n:ℝ) := by
    simpa only [one_div,inv_pow] using potentialDepth_covers hn
  have ch := potential_charge_constant hn ha
  have hk : ((m-4:ℕ):ℝ) = (m:ℝ)-4 := by rw [Nat.cast_sub h4.le]; norm_num
  have hpos : 0 < (m:ℝ)-4 := by exact sub_pos.mpr (by exact_mod_cast h4)
  have bound : 2*((L:ℝ)+1) ≤ ((m-4:ℕ):ℝ)*C := by
    rw [hk,mul_comm ((m:ℝ)-4) C]
    exact (div_le_iff₀ hpos).mp ch
  have hout := good_trace_column r hA hT (by dsimp [δ]; positivity)
    (show 0 < 1/(n:ℝ) by positivity) hgrid h4 bound
  rw [hy,hv] at hout
  exact ⟨hout.1,fun i => (hout.2 i).trans (by change _ ≤ v+e; dsimp [T,δ] at *; linarith only [herr])⟩

#print axioms produce_trace
#print axioms feasible_output
end
end Paper01.Upper.DenseStage
