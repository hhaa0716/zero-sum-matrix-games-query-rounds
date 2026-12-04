import DenseStage
import GroupMarks

/-! Section 5. A threshold trial pre-reads samples from the current count
groups, and retains the chosen empirical dual rows. Marked rows are *not*
automatically queried. The output uses the actual constrained LP choices
and their sampled payoff estimates. -/
namespace Paper01.Upper.GroupedTrial

open Finset DenseRun DenseStage Paper01.DensePotential
open scoped Classical BigOperators
noncomputable section

variable {n N k : ℕ}

/-- All physical rows read by the moment the t-th center is computed.
At t=T no new group sample is made, but the final dual rows are present. -/
def rows (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n)) (T t : ℕ) : Set (Fin n) :=
  {i | (∃ u ≤ t, u < T ∧ ∃ h, i ∈ draws u h) ∨
       (∃ u < t, ∃ r, tape.dualRows u r = i)}

theorem rows_mono (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n)) (T : ℕ) :
    Monotone (rows tape draws T) := by
  intro s t hst r hr
  rcases hr with ⟨u,hu,ht,w⟩ | ⟨u,hu,w⟩
  · exact Or.inl ⟨u,hu.trans hst,ht,w⟩
  · exact Or.inr ⟨u,hu.trans_le hst,w⟩

def data (A : Matrix n) (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n))
    (T : ℕ) (v δ : ℝ) (L t : ℕ) :=
  localData A (rows tape draws T t) tape v δ L t

def marks (d : ℕ → Local n) (v δ : ℝ) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun i => v+4*δ < (d t).est i

def markTimes (M : ℕ → Finset (Fin n)) (T : ℕ) (i : Fin n) : Finset (Fin T) :=
  univ.filter fun t => i ∈ M t

theorem marked_times_card (M : ℕ → Finset (Fin n)) (T : ℕ) (i : Fin n) :
    (markTimes M T i).card = GroupMarks.tally M T i := by
  have tally_sum (t : ℕ) :
      GroupMarks.tally M t i = ∑ u ∈ range t, if i ∈ M u then 1 else 0 := by
    induction t with
    | zero => simp [GroupMarks.tally]
    | succ t ih => rw [GroupMarks.tally, sum_range_succ, ih]
  rw [tally_sum, ← Fin.sum_univ_eq_sum_range]
  simp [markTimes]

/-- Each sampling guarantee is uniform over the strategies that satisfy the
queried rows, as required when selecting the primal solution afterwards. -/
def GroupCover (A : Matrix n) (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n))
    (T : ℕ) (v δ η : ℝ) (L : ℕ) : Prop :=
  let d := data A tape draws T v δ L
  ∀ t < T, ∀ h : ℕ, ∀ y : Fin n → ℝ, Prob y →
    (∀ i ∈ draws t h, DTdot y (A i) ≤ v+δ) →
    (((GroupMarks.group (marks d v δ) t h).filter
       (fun i => v+3*δ < DTdot y (A i))).card : ℝ) ≤
      η * (GroupMarks.group (marks d v δ) t h).card

def column (A : Matrix n) (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n))
    (T : ℕ) (v δ : ℝ) (L : ℕ) : Fin n → ℝ :=
  let d := data A tape draws T v δ L
  InverseMix.denseMix (T := T) (fun t => (d t).opt.columns) (fun t => (d t).opt.value) v δ

theorem group_guarantee [NeZero n] (A : Matrix n) (tape : Tape n N k)
    (draws : ℕ → ℕ → Finset (Fin n)) (T : ℕ) (v δ η : ℝ) (L m : ℕ) (hδ : 0 ≤ δ)
    (last : (RestrictedSolve.feasible A (rows tape draws T T) v).Nonempty)
    (good : ∀ t < T, SampleGood A (rows tape draws T t) tape v δ L m t)
    (gc : GroupCover A tape draws T v δ η L) :
    GroupMarks.GoodGroups (marks (data A tape draws T v δ L) v δ) T η := by
  let d := data A tape draws T v δ L
  have opt (t : ℕ) (ht : t < T) := local_opt A (rows tape draws T t) tape v δ L t hδ
    (show (RestrictedSolve.feasible A (rows tape draws T t) v).Nonempty by
      obtain ⟨z, hz⟩ := last
      exact ⟨z,hz.1,fun i hi => hz.2 i (rows_mono tape draws T ht.le hi)⟩)
  apply GroupMarks.good_of_estimates (fun t i => DTdot (d t).opt.columns (A i)) (fun t => (d t).est)
  · intro t ht h
    apply gc t ht h _ (opt t ht).1.1
    exact fun i hi => (opt t ht).1.2 i (Or.inl ⟨t,le_rfl,ht,h,hi⟩)
  · intro t ht i
    have est : |(d t).est i - DTdot (d t).opt.columns (A i)| ≤ δ := (good t ht).estimate i
    linarith [(abs_le.mp est).2]
  · intro t _ i hi
    exact (mem_filter.mp hi).2

theorem actual_output [NeZero n] (hn : 1 < n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n)) (T : ℕ) (hT : 0<T)
    (v δ a : ℝ) (hδ : 0<δ) (ha : 0<a)
    (last : (RestrictedSolve.feasible A (rows tape draws T T) v).Nonempty)
    (good : ∀ t < T, SampleGood A (rows tape draws T t) tape v δ (potentialDepth n) (clippingExponent n a) t)
    (gc : GroupCover A tape draws T v δ ((n:ℝ)^(-a)/(T:ℝ)) (potentialDepth n)) :
    let y := column A tape draws T v δ (potentialDepth n)
    Prob y ∧ ∀ i, DTdot y (A i) ≤ v + 5*δ + ((⌈1/a⌉₊+1:ℕ):ℝ) * ((8/a)+3*T*δ)/(T:ℝ)^2 := by
  let L := potentialDepth n
  let m := clippingExponent n a
  let B := rows tape draws T
  let d := data A tape draws T v δ L
  have mono := rows_mono tape draws T
  have ne (t : ℕ) (ht : t ≤ T) : (RestrictedSolve.feasible A (B t) v).Nonempty := by
    obtain ⟨z,hz⟩ := last
    exact ⟨z,hz.1,fun i hi => hz.2 i (mono ht hi)⟩
  have cen (t : ℕ) (ht : t ≤ T) := local_center A (B t) tape v δ L t (ne t ht)
  have opt (t : ℕ) (ht : t < T) := local_opt A (B t) tape v δ L t hδ.le (ne t ht.le)
  have cent (t : ℕ) (ht : t ≤ T) :
      (d t).center ∈ Paper01.DensePotential.feasible A (B t).toFinset v ∧
      ∀ z ∈ Paper01.DensePotential.feasible A (B t).toFinset v, potential L (d t).center ≤ potential L z := by
    have eqv : RestrictedSolve.feasible A (B t) v = Paper01.DensePotential.feasible A (B t).toFinset v := by
      ext z
      simp only [RestrictedSolve.feasible, Paper01.DensePotential.feasible, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_toFinset, DenseTransfer.dot, mul_comm]
    rw [← eqv]
    exact cen t ht
  let charge (t : Fin T) := clipped m (1/(n:ℝ)) (d t).center (d (t+1:ℕ)).center
  have total : ∑ t, charge t ≤ 8/a := by
    change ∑ t : Fin T, clipped m (1/(n:ℝ)) (d t).center (d (t+1:ℕ)).center ≤ 8/a
    rw [Fin.sum_univ_eq_sum_range (f := fun t => clipped m (1/(n:ℝ)) (d t).center (d (t+1)).center)]
    apply actual_centers_charge (by omega) A (fun t => (B t).toFinset) v a ha _ _ cent
    intro t _ i hi
    exact Set.mem_toFinset.mpr (mono (Nat.le_succ t) (Set.mem_toFinset.mp hi))
  have cost (t : Fin T) : (d t).opt.value ≤ v+2*δ+charge t := by
    have hc : Prob (d t).center := (cen t t.isLt.le).1.1
    have hn' := (cen (t+1) (by omega)).1
    apply DenseTransfer.transfer (B t) (B (t+1)) (Set.range (tape.covered t))
      (mono (Nat.le_succ _)) hA _ (fun j => mul_nonneg (by positivity)
        (by linarith [hc.1 j, (by positivity : (0:ℝ) ≤ 1 / n)] : 0 ≤ ((d t).center j + 1/(n:ℝ))/2))
      ((Paper01.ColumnSampling.covers_iff_transfer ..).mp (good t t.isLt).cover) hn'.1 hn'.2
      (ZeroError.empiricalMix (Nat.succ_pos k) (tape.dualRows t)).property _
      (fun z hz hb => (opt t t.isLt).2.2.2 z ⟨hz,hb⟩) (good t t.isLt).empirical
    intro i hi
    by_contra nz
    have pos := lt_of_le_of_ne ((ZeroError.empiricalMix (Nat.succ_pos k)
      (tape.dualRows t)).property.1 i) (Ne.symm nz)
    exact hi (Or.inr ⟨t,Nat.lt_succ_self _,ZeroError.empirical_support _ _ pos⟩)
  let M := marks d v δ
  have perGroup := group_guarantee A tape draws T v δ _ L m hδ.le last good gc
  have limited (i : Fin n) : (markTimes M T i).card ≤ ⌈1/a⌉₊+1 := by
    rw [marked_times_card]
    exact (GroupMarks.section_five_no_abort hn hT le_rfl ha _ perGroup i).le
  obtain ⟨hy, hpay⟩ := InverseMix.dense_trial_mixture hT A (fun t => (d t).opt.columns)
    (fun t => (d t).opt.value) charge (markTimes M T) v δ (8/a) hδ
    (fun t => (opt t t.isLt).1.1) (fun _ => sum_nonneg fun _ _ => le_max_right _ _) total cost
    (fun t i => (payoff_eq ..).trans_le (DenseTransfer.true_primal_le (B t)
      (Set.range (tape.covered t)) (fun i j => (hA i j).2) (opt t t.isLt).1.1 (opt t t.isLt).2.2.1 i))
    (fun i t clean => by
      rw [payoff_eq]
      have low : (d t).est i ≤ v+4*δ := le_of_not_gt (fun h => clean
        (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
      have acc : |(d t).est i - DTdot (d t).opt.columns (A i)| ≤ δ := (good t t.isLt).estimate i
      linarith [(abs_le.mp acc).1]) limited
  exact ⟨hy, fun i => (payoff_eq ..).symm.trans_le (hpay i)⟩

#print axioms actual_output
end
end Paper01.Upper.GroupedTrial
