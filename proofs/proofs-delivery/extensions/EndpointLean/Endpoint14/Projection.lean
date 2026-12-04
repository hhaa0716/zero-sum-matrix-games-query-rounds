import Endpoint14.Fibers

/-! Appendix I.14.  Write the rows as the disjoint union of bought and
unbought rows.  The restricted LP has a single extra constant row. -/
namespace Endpoint14.Projection

open HiddenPath Endpoint14.Weights

variable {I O J : Type} [Fintype I] [Fintype O] [Fintype J]

def restricted (A : I ⊕ O → J → ℚ) (d : ℚ) : I ⊕ Unit → J → ℚ :=
  Sum.elim (fun i => A (.inl i)) (fun _ _ => -d)

def collapse : I ⊕ O → I ⊕ Unit := Sum.elim Sum.inl (fun _ => Sum.inr ())

theorem weak_duality {R C : Type} [Fintype R] [Fintype C]
    (A : R → C → ℚ) (p : Strategy R) (q : Strategy C) (l u : ℚ)
    (hl : ∀ j, l ≤ payoff p (fun i => A i j))
    (hu : ∀ i, payoff q (A i) ≤ u) : l ≤ u := by
  calc
    l = ∑ j, q.weight j * l := by rw [← Finset.sum_mul, q.total, one_mul]
    _ ≤ ∑ j, q.weight j * payoff p (fun i => A i j) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hl j) (q.nonneg j))
    _ = ∑ i, p.weight i * payoff q (A i) := by
      simp only [payoff, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    _ ≤ ∑ i, p.weight i * u :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i) (p.nonneg i))
    _ = u := by rw [← Finset.sum_mul, p.total, one_mul]

omit [Fintype J] in
/-- A single strategy works on all columns. For each column, either its
unbought entries are nonpositive, or its bought contribution alone already
attains the weak threshold. All bought negative entries are retained. -/
theorem projected_guarantee (A : I ⊕ O → J → ℚ) (p : Strategy (I ⊕ O))
    (v e d : ℚ) (he : 0 ≤ e) (hd : 0 ≤ d)
    (optimal : ∀ j, v ≤ payoff p (fun i => A i j))
    (good : ∀ j, (∀ o, A (.inr o) j ≤ 0) ∨
      v-e ≤ ∑ i, p.weight (.inl i) * A (.inl i) j) :
    ∀ j, v-e-d ≤ payoff (push p collapse) (fun i => restricted A d i j) := by
  intro j
  have kept : v-e ≤ ∑ i, p.weight (.inl i) * A (.inl i) j := by
    rcases good j with hj | hj
    · have neg : (∑ o, p.weight (.inr o) * A (.inr o) j) ≤ 0 :=
        Finset.sum_nonpos (fun o _ => mul_nonpos_of_nonneg_of_nonpos (p.nonneg _) (hj o))
      have opt := optimal j
      simp only [payoff, Fintype.sum_sum_type] at opt
      linarith
    · exact hj
  have mass : (∑ o : O, p.weight (.inr o)) ≤ 1 := by
    have total := p.total
    rw [Fintype.sum_sum_type] at total
    linarith [show 0 ≤ ∑ i : I, p.weight (.inl i) from
      Finset.sum_nonneg (fun _ _ => p.nonneg _)]
  rw [payoff_push]
  simp only [payoff, Fintype.sum_sum_type, collapse, restricted, Sum.elim_inl, Sum.elim_inr,
    ← Finset.sum_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr mass) hd]

/-- Any realized reduced value is enclosed by the two certificate bounds.
The lower end uses the same fixed optimal row strategy in every good group.
The upper end uses a true strategy implementing the virtual row guarantee. -/
theorem projection_interval (A : I ⊕ O → J → ℚ) (p : Strategy (I ⊕ O))
    (q : Strategy J) (z : Strategy (I ⊕ O)) (v e d w : ℚ) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hp : ∀ j, v ≤ payoff p (fun i => A i j)) (hq : ∀ i, payoff q (A i) ≤ v)
    (virtual : ∀ j, -d ≤ payoff z (fun i => A i j))
    (good : ∀ j, (∀ o, A (.inr o) j ≤ 0) ∨
      v-e ≤ ∑ i, p.weight (.inl i) * A (.inl i) j)
    (reduced : HasValue (restricted A d) w) : v-e-d ≤ w ∧ w ≤ v := by
  obtain ⟨x,y,hx,hy⟩ := reduced
  constructor
  · exact weak_duality _ _ y _ _ (projected_guarantee A p v e d he hd hp good) hy
  · apply weak_duality _ x q w v hx
    intro i
    cases i with
    | inl i => exact hq (.inl i)
    | inr u =>
      change payoff q (fun _ => -d) ≤ v
      rw [payoff_const]
      exact weak_duality A z q _ _ virtual hq

open Phase

omit [Fintype J] in
/-- A purchased positive anchor and one unbought nonzero use up both slots. -/
theorem other_zero (B : I ⊕ O → J → Entry) (j : J) (u : I) (o : O)
    (sparse : (Finset.univ.filter (fun r => B r j ≠ .zero)).card ≤ 2)
    (hit : B (.inl u) j = .pos) (live : B (.inr o) j ≠ .zero)
    (r : I ⊕ O) (ha : r ≠ .inl u) (hb : r ≠ .inr o) : B r j = .zero := by
  classical
  by_contra h
  have hh : B (.inl u) j ≠ .zero := by rw [hit]; decide
  have sub : ({r, Sum.inl u, Sum.inr o} : Finset (I ⊕ O)) ⊆
      Finset.univ.filter (fun s => B s j ≠ .zero) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp_all
  have count := (Finset.card_le_card sub).trans sparse
  simp [ha, hb] at count

omit [Fintype J] in
/-- Uniform play on the unbought rows realizes the virtual row. Each
column has at most one unbought negative entry after a positive anchor is hit. -/
theorem uniform_virtual [Nonempty O] (B : I ⊕ O → J → Entry)
    (sparse : ∀ j, (Finset.univ.filter (fun r => B r j ≠ .zero)).card ≤ 2)
    (hit : ∀ j, ∃ u : I, B (.inl u) j = .pos) :
    ∀ j, -(1 / (Fintype.card O : ℚ)) ≤
      payoff (push (Fibers.uniform O) (Sum.inr : O → I ⊕ O)) (fun i => (B i j).pay) := by
  classical
  intro j
  obtain ⟨u, hu⟩ := hit j
  have low : (-1 : ℚ) ≤ ∑ o : O, (B (.inr o) j).pay := by
    by_cases ex : ∃ w : O, B (.inr w) j = .neg
    · obtain ⟨w, hw⟩ := ex
      have val (o : O) : (B (.inr o) j).pay = if o = w then -1 else 0 := by
        split_ifs with h
        · subst o
          simp [hw, Entry.pay]
        · have neq : B (.inr w) j ≠ .zero := by rw [hw]; decide
          rw [other_zero B j u w (sparse j) hu neq (.inr o) (by simp) (by simpa using h)]
          rfl
      simp [val]
    · have z : 0 ≤ ∑ o : O, (B (.inr o) j).pay := by
        apply Finset.sum_nonneg
        intro o _
        have hn : B (.inr o) j ≠ .neg := fun h => ex ⟨o,h⟩
        cases h : B (.inr o) j <;> simp_all [Entry.pay]
      linarith
  rw [payoff_push]
  simp only [payoff, Fibers.uniform, ← Finset.mul_sum]
  have nonneg : 0 ≤ 1 / (Fintype.card O : ℚ) := by positivity
  linarith [mul_le_mul_of_nonneg_left low nonneg]

/-- Deterministic two-sparse conclusion at the end of Phase 2. The only
event hypothesis is the algorithmic one: each still-external positive
belongs to a group whose anchor is noncritical for this fixed optimizer. -/
theorem sparse_projection_interval [Nonempty O] (B : I ⊕ O → J → Entry)
    (p : Strategy (I ⊕ O)) (q : Strategy J) (v e w : ℚ) (he : 0 ≤ e)
    (hp : ∀ j, v ≤ payoff p (fun i => (B i j).pay))
    (hq : ∀ i, payoff q (fun j => (B i j).pay) ≤ v)
    (sparse : ∀ j, (Finset.univ.filter (fun r => B r j ≠ .zero)).card ≤ 2)
    (hit : ∀ j, ∃ u : I, B (.inl u) j = .pos)
    (cleared : ∀ (j : J) (u : I) (o : O), B (.inl u) j = .pos →
      B (.inr o) j = .pos → v-e ≤ p.weight (.inl u))
    (reduced : HasValue
      (restricted (fun i j => (B i j).pay) (1 / (Fintype.card O : ℚ))) w) :
    v-e-1/(Fintype.card O : ℚ) ≤ w ∧ w ≤ v := by
  classical
  apply projection_interval (fun i j => (B i j).pay) p q _ v e _ w he
    (by positivity) hp hq (uniform_virtual B sparse hit) _ reduced
  intro j
  by_cases ex : ∃ o : O, B (.inr o) j = .pos
  · obtain ⟨o, ho⟩ := ex
    obtain ⟨u, hu⟩ := hit j
    right
    have neq : B (.inr o) j ≠ .zero := by rw [ho]; decide
    have term (i : I) : (B (.inl i) j).pay = if u = i then 1 else 0 := by
      split_ifs with h
      · subst i
        simp [hu, Entry.pay]
      · have hi : i ≠ u := Ne.symm h
        rw [other_zero B j u o (sparse j) hu neq (.inl i) (by simpa using hi) (by simp)]
        rfl
    simpa [term, mul_ite] using (show v-e ≤ p.weight (.inl u) from cleared j u o hu ho)
  · left
    intro o
    have hn : B (.inr o) j ≠ .pos := fun h => ex ⟨o,h⟩
    cases h : B (.inr o) j <;> simp_all [Entry.pay]

omit [Fintype J] in
/-- A critical column whose only purchased nonzero is its positive anchor
must use a heavy outside row of this same optimal strategy. -/
theorem critical_forces_heavy (B : I ⊕ O → J → Entry) (p : Strategy (I ⊕ O))
    (j : J) (u : I) (v e : ℚ) (he : 0 ≤ e)
    (hp : v ≤ payoff p (fun i => (B i j).pay))
    (sparse : (Finset.univ.filter (fun r => B r j ≠ .zero)).card ≤ 2)
    (hit : B (.inl u) j = .pos) (single : ∀ i : I, i ≠ u → B (.inl i) j = .zero)
    (critical : p.weight (.inl u) < v-e) :
    ∃ o : O, B (.inr o) j = .pos ∧ e < p.weight (.inr o) := by
  classical
  have inside (i : I) : (B (.inl i) j).pay = if i = u then 1 else 0 := by
    split_ifs with h
    · subst i
      simp [hit, Entry.pay]
    · simp [single i h, Entry.pay]
  simp only [payoff, Fintype.sum_sum_type] at hp
  have keep : (∑ i : I, p.weight (.inl i) * (B (.inl i) j).pay) =
      p.weight (.inl u) := by simp [inside, mul_ite]
  rw [keep] at hp
  by_cases ex : ∃ o : O, B (.inr o) j = .pos
  · obtain ⟨w, hw⟩ := ex
    refine ⟨w, hw, ?_⟩
    have neq : B (.inr w) j ≠ .zero := by rw [hw]; decide
    have entries (o : O) : (B (.inr o) j).pay = if o = w then 1 else 0 := by
      split_ifs with h
      · subst o
        simp [hw, Entry.pay]
      · rw [other_zero B j u w sparse hit neq (.inr o) (by simp) (by simpa using h)]
        rfl
    simp [entries, mul_ite] at hp
    linarith
  · exfalso
    have neg : (∑ o : O, p.weight (.inr o) * (B (.inr o) j).pay) ≤ 0 := by
      apply Finset.sum_nonpos
      intro o _
      apply mul_nonpos_of_nonneg_of_nonpos (p.nonneg _)
      have hn : B (.inr o) j ≠ .pos := fun h => ex ⟨o,h⟩
      cases h : B (.inr o) j <;> simp_all [Entry.pay]
    linarith

/-- Any finite collection of heavy actions, even when collected across
different critical groups, is controlled by one total probability mass. -/
theorem heavy_count {R : Type} [Fintype R] (p : Strategy R) (H : Finset R) (e : ℚ)
    (heavy : ∀ i ∈ H, e ≤ p.weight i) : (H.card : ℚ) * e ≤ 1 := by
  calc
    (H.card : ℚ) * e = ∑ _ ∈ H, e := by simp
    _ ≤ ∑ i ∈ H, p.weight i := Finset.sum_le_sum heavy
    _ ≤ ∑ i, p.weight i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ H) (fun i _ _ => p.nonneg i)
    _ = 1 := p.total

/-- The paper uses the generally irrational threshold 1/(8 log n).  The
optimizer and both LP values remain rational.  Density of the rationals
allows the critical-group hypothesis to use the stated real threshold. -/
theorem real_threshold [Nonempty O] (B : I ⊕ O → J → Entry)
    (p : Strategy (I ⊕ O)) (q : Strategy J) (v w : ℚ) (e : ℝ) (he : 0 ≤ e)
    (hp : ∀ j, v ≤ payoff p (fun i => (B i j).pay))
    (hq : ∀ i, payoff q (fun j => (B i j).pay) ≤ v)
    (sparse : ∀ j, (Finset.univ.filter (fun r => B r j ≠ .zero)).card ≤ 2)
    (hit : ∀ j, ∃ u : I, B (.inl u) j = .pos)
    (cleared : ∀ (j : J) (u : I) (o : O), B (.inl u) j = .pos →
      B (.inr o) j = .pos → (v : ℝ)-e ≤ p.weight (.inl u))
    (reduced : HasValue
      (restricted (fun i j => (B i j).pay) (1 / (Fintype.card O : ℚ))) w) :
    (v : ℝ)-e-1/(Fintype.card O : ℝ) ≤ w ∧ w ≤ v := by
  let d : ℚ := 1 / (Fintype.card O : ℚ)
  have bd (a : ℚ) (ha : e ≤ (a : ℝ)) : v-a-d ≤ w ∧ w ≤ v := by
    have na : 0 ≤ (a : ℝ) := he.trans ha
    apply sparse_projection_interval B p q v a w (by exact_mod_cast na) hp hq sparse hit _ reduced
    intro j u o hu ho
    have h : (v : ℝ) - a ≤ p.weight (.inl u) := (sub_le_sub_left ha _).trans (cleared j u o hu ho)
    exact_mod_cast h
  have cast_d : (d : ℝ) = 1 / (Fintype.card O : ℝ) := by simp [d]
  rw [← cast_d]
  constructor
  · by_contra! h
    obtain ⟨a, ha, za⟩ := exists_rat_btwn (show e < (v : ℝ)-w-d by linarith)
    have hq' := (bd a ha.le).1
    have hr : (v : ℝ) - a - d ≤ w := by exact_mod_cast hq'
    linarith
  · obtain ⟨a, ha⟩ := exists_rat_gt e
    exact (bd a ha.le).2

omit [Fintype J] in
theorem critical_forces_heavy_real (B : I ⊕ O → J → Entry) (p : Strategy (I ⊕ O))
    (j : J) (u : I) (v : ℚ) (e : ℝ) (he : 0 ≤ e)
    (hp : v ≤ payoff p (fun i => (B i j).pay))
    (sparse : (Finset.univ.filter (fun r => B r j ≠ .zero)).card ≤ 2)
    (hit : B (.inl u) j = .pos) (single : ∀ i : I, i ≠ u → B (.inl i) j = .zero)
    (critical : (p.weight (.inl u) : ℝ) < v-e) :
    ∃ o : O, B (.inr o) j = .pos ∧ e < (p.weight (.inr o) : ℝ) := by
  obtain ⟨a, ha, za⟩ := exists_rat_btwn (show e < (v : ℝ) - p.weight (.inl u) by linarith)
  have nonneg : (0 : ℝ) ≤ a := he.trans ha.le
  have gap : (p.weight (.inl u) : ℝ) < (v : ℝ) - (a : ℝ) := by linarith
  obtain ⟨o, ho, hw⟩ := critical_forces_heavy B p j u v a (by exact_mod_cast nonneg)
    hp sparse hit single (by exact_mod_cast gap)
  exact ⟨o, ho, ha.trans (by exact_mod_cast hw)⟩

theorem heavy_count_real {R : Type} [Fintype R] (p : Strategy R) (H : Finset R) (e : ℝ)
    (heavy : ∀ i ∈ H, e ≤ (p.weight i : ℝ)) : (H.card : ℝ) * e ≤ 1 := by
  calc
    (H.card : ℝ) * e = ∑ _ ∈ H, e := by simp
    _ ≤ ∑ i ∈ H, (p.weight i : ℝ) := Finset.sum_le_sum heavy
    _ ≤ ∑ i, (p.weight i : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ H) (fun i _ _ => by exact_mod_cast p.nonneg i)
    _ = 1 := by exact_mod_cast p.total

end Endpoint14.Projection
