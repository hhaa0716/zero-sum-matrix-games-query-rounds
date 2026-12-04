import VirtualRow
import Mathlib.Tactic

/-! §9: the degree-one, two-sided virtual-action core. The first batch
supplies the baselines; the second reads the high rows and low columns.
For a matching of exceptional entries, this determines every real entry
in the retained core. A saddle certificate for that finite game lifts to
two genuine mixed strategies with full gap at most 2U/M. -/

namespace Paper01.Upper.DegreeOne

open VirtualRow
open scoped BigOperators
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def KeepRow (High : I → Prop) (Low : J → Prop) (E : I → J → 𝕜) (i : I) : Prop :=
  High i ∨ ∃ j, Low j ∧ E i j ≠ 0

def KeepCol (High : I → Prop) (Low : J → Prop) (E : I → J → 𝕜) (j : J) : Prop :=
  Low j ∨ ∃ i, High i ∧ E i j ≠ 0

def SparseCols (E : I → J → 𝕜) : Prop :=
  ∀ j, (Finset.univ.filter (fun i => E i j ≠ 0)).card ≤ 1

def SparseRows (E : I → J → 𝕜) : Prop :=
  ∀ i, (Finset.univ.filter (fun j => E i j ≠ 0)).card ≤ 1

omit [Fintype J] [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing 𝕜] in
theorem same_row_of_edges (E : I → J → 𝕜) (sparse : SparseCols E) {i i' j}
    (he : E i j ≠ 0) (he' : E i' j ≠ 0) : i = i' := by
  apply (Finset.card_le_one_iff.mp (sparse j))
  · simp [he]
  · simp [he']

omit [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing 𝕜] in
theorem retained_closed (High : I → Prop) (Low : J → Prop) (E : I → J → 𝕜)
    (rs : SparseRows E) (cs : SparseCols E) {i j} (he : E i j ≠ 0) :
    KeepRow High Low E i ↔ KeepCol High Low E j := by
  constructor
  · rintro (hi | ⟨j', hl, hedge⟩)
    · exact Or.inr ⟨i, hi, he⟩
    · have h := same_row_of_edges (fun j i => E i j) rs (i := j) (i' := j') he hedge
      exact Or.inl (h ▸ hl)
  · rintro (hl | ⟨i', hi, hedge⟩)
    · exact Or.inr ⟨j, hl, he⟩
    · have h := same_row_of_edges E cs he hedge
      exact Or.inl (h ▸ hi)

omit [Fintype I] [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing 𝕜] in
/-- If two deviations tables agree at all cells read in batch two, they
agree on every retained row, including its cells outside the core.
Transposition gives the analogous column statement. -/
theorem determined (High : I → Prop) (Low : J → Prop) (E E' : I → J → 𝕜)
    (rs : SparseRows E) (rs' : SparseRows E')
    (obs : ∀ i j, High i ∨ Low j → E i j = E' i j)
    {i : I} (hi : KeepRow High Low E i) (j : J) : E i j = E' i j := by
  rcases hi with hi | ⟨j₀, hl, hedge⟩
  · exact obs i j (Or.inl hi)
  · have hagree := obs i j₀ (Or.inr hl)
    by_cases h : j = j₀
    · simpa [h] using hagree
    · have hzero (F : I → J → 𝕜) (hF : SparseRows F) (hedgeF : F i j₀ ≠ 0) :
          F i j = 0 := by
        by_contra hn
        exact h (same_row_of_edges (fun j i => F i j) hF hn hedgeF)
      rw [hzero E rs hedge, hzero E' rs' (hagree ▸ hedge)]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem retention_from_observations (High : I → Prop) (Low : J → Prop)
    (E E' : I → J → 𝕜) (obs : ∀ i j, High i ∨ Low j → E i j = E' i j) :
    (∀ i, KeepRow High Low E i ↔ KeepRow High Low E' i) ∧
    (∀ j, KeepCol High Low E j ↔ KeepCol High Low E' j) := by
  constructor
  · intro i; unfold KeepRow
    apply or_congr_right
    apply exists_congr; intro j
    exact and_congr_right fun hj => by rw [obs i j (Or.inr hj)]
  · intro j; unfold KeepCol
    apply or_congr_right
    apply exists_congr; intro i
    exact and_congr_right fun hi => by rw [obs i j (Or.inl hi)]

/- The quantities below are pure-response expectations in the finite core.
The real strategy probabilities vanish off the retained actions. Its remaining
mass belongs to the virtual action. -/
structure Weights {K : Type*} [Fintype K] (Keep : K → Prop) where
  real : K → 𝕜
  virtual : 𝕜
  real_nonneg : ∀ k, 0 ≤ real k
  virtual_nonneg : 0 ≤ virtual
  outside : ∀ k, ¬ Keep k → real k = 0
  total : (∑ k, real k) + virtual = 1

theorem Weights.virtual_le_one {K : Type*} [Fintype K] {Keep : K → Prop} (x : Weights (𝕜 := 𝕜) Keep) :
    x.virtual ≤ 1 := by
  have hr := Finset.sum_nonneg (s := Finset.univ) (fun k _ => x.real_nonneg k)
  linarith [x.total]

omit [DecidableEq I] [DecidableEq J] in
/-- Separation for omitted columns. Inside columns are precisely the usual
real-column constraints of the core; the missing columns follow from its
single virtual-column constraint and the matching closure. -/
theorem extend_row (b : I → 𝕜) (c : J → 𝕜) (E : I → J → 𝕜)
    (t q w : 𝕜) (rs : SparseRows E) (cs : SparseCols E)
    (x : Weights (𝕜 := 𝕜) (KeepRow (fun i => t < b i) (fun j => c j < q) E))
    (inside : ∀ j, KeepCol (fun i => t < b i) (fun j => c j < q) E j →
      w ≤ (∑ i, x.real i * (b i + c j + E i j)) + x.virtual * (t + c j))
    (virt : w ≤ (∑ i, x.real i * (b i + q)) + x.virtual * (t + q)) :
    ∀ j, w ≤ (∑ i, x.real i * (b i + c j + E i j)) + x.virtual * (t + c j) := by
  intro j
  by_cases hj : KeepCol (fun i => t < b i) (fun j => c j < q) E j
  · exact inside j hj
  have hq : q ≤ c j := le_of_not_gt (fun h => hj (Or.inl h))
  apply virt.trans
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    by_cases hr : KeepRow (fun i => t < b i) (fun j => c j < q) E i
    · have hz : E i j = 0 := by
        by_contra he
        exact hj ((retained_closed _ _ E rs cs he).mp hr)
      apply mul_le_mul_of_nonneg_left _ (x.real_nonneg i)
      linarith
    · simp [x.outside i hr]
  · exact mul_le_mul_of_nonneg_left (by linarith) x.virtual_nonneg

omit [DecidableEq I] [DecidableEq J] in
/-- The column side of separation is stated with the original payoff signs. -/
theorem extend_col (b : I → 𝕜) (c : J → 𝕜) (E : I → J → 𝕜)
    (t q w : 𝕜) (rs : SparseRows E) (cs : SparseCols E)
    (y : Weights (𝕜 := 𝕜) (KeepCol (fun i => t < b i) (fun j => c j < q) E))
    (inside : ∀ i, KeepRow (fun i => t < b i) (fun j => c j < q) E i →
      (∑ j, y.real j * (b i + c j + E i j)) + y.virtual * (b i + q) ≤ w)
    (virt : (∑ j, y.real j * (t + c j)) + y.virtual * (t + q) ≤ w) :
    ∀ i, (∑ j, y.real j * (b i + c j + E i j)) + y.virtual * (b i + q) ≤ w := by
  intro i
  by_cases hi : KeepRow (fun i => t < b i) (fun j => c j < q) E i
  · exact inside i hi
  have ht : b i ≤ t := le_of_not_gt (fun h => hi (Or.inl h))
  refine le_trans ?_ virt
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    by_cases hc : KeepCol (fun i => t < b i) (fun j => c j < q) E j
    · have hz : E i j = 0 := by
        by_contra he
        exact hi ((retained_closed _ _ E rs cs he).mpr hc)
      apply mul_le_mul_of_nonneg_left _ (y.real_nonneg j)
      linarith
    · simp [y.outside j hc]
  · exact mul_le_mul_of_nonneg_left (by linarith) y.virtual_nonneg

/-- The four pure responses of the core, partitioned into genuine and
virtual actions. These are exactly the inequalities of a finite saddle. -/
structure CoreCertificate (b : I → 𝕜) (c : J → 𝕜) (E : I → J → 𝕜) (t q w : 𝕜) where
  x : Weights (𝕜 := 𝕜) (KeepRow (fun i => t < b i) (fun j => c j < q) E)
  y : Weights (𝕜 := 𝕜) (KeepCol (fun i => t < b i) (fun j => c j < q) E)
  xInside : ∀ j, KeepCol (fun i => t < b i) (fun j => c j < q) E j →
    w ≤ (∑ i, x.real i * (b i + c j + E i j)) + x.virtual * (t + c j)
  xVirtual : w ≤ (∑ i, x.real i * (b i + q)) + x.virtual * (t + q)
  yInside : ∀ i, KeepRow (fun i => t < b i) (fun j => c j < q) E i →
    (∑ j, y.real j * (b i + c j + E i j)) + y.virtual * (b i + q) ≤ w
  yVirtual : (∑ j, y.real j * (t + c j)) + y.virtual * (t + q) ≤ w

/-- The true output weights, both one-sided security bounds, and the full
saddle gap. The two intermediate values t and q need only bound the
selected sets of real actions; ties in the ranking cause no difficulty. -/
theorem lift_core (b : I → 𝕜) (c : J → 𝕜) (E A : I → J → 𝕜) (t q w U s : 𝕜)
    (entries : ∀ i j, A i j = b i + c j + E i j)
    (bound : ∀ i j, -U ≤ E i j ∧ E i j ≤ U) (hU : 0 ≤ U) (hs : 0 < s)
    (rs : SparseRows E) (cs : SparseCols E)
    (top : Finset I) (bottom : Finset J) (hne : top.Nonempty)
    (hsize : bottom.card = top.card) (hM : 2 * U / s ≤ top.card)
    (htop : ∀ i ∈ top, t ≤ b i) (hbottom : ∀ j ∈ bottom, c j ≤ q)
    (C : CoreCertificate b c E t q w) :
    ∃ (x : I → 𝕜) (y : J → 𝕜),
      x = redistribute top C.x.real C.x.virtual ∧
      y = redistribute bottom C.y.real C.y.virtual ∧
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
      (∀ j, w - U/top.card ≤ ∑ i, x i * A i j) ∧
      (∀ i, (∑ j, y j * A i j) ≤ w + U/top.card) ∧
      (∀ i j, (∑ j', y j' * A i j') - (∑ i', x i' * A i' j) ≤ s) := by
  classical
  let X := redistribute top C.x.real C.x.virtual
  let Y := redistribute bottom C.y.real C.y.virtual
  have hbot : bottom.Nonempty := Finset.card_pos.mp (hsize ▸ hne.card_pos)
  obtain ⟨hX, hmX⟩ := redistribute_strategy top hne C.x.real C.x.virtual
    C.x.real_nonneg C.x.virtual_nonneg C.x.total
  obtain ⟨hY, hmY⟩ := redistribute_strategy bottom hbot C.y.real C.y.virtual
    C.y.real_nonneg C.y.virtual_nonneg C.y.total
  have hε : 0 ≤ U / (top.card : 𝕜) := by positivity
  have lower (j : J) : w - U/top.card ≤ ∑ i, X i * A i j := by
    apply redistribute_secures top C.x.real C.x.virtual w (U/top.card) A (fun j => t+c j)
      C.x.virtual_nonneg C.x.virtual_le_one hε
    · intro j'
      simpa only [entries] using extend_row b c E t q w rs cs C.x C.xInside C.xVirtual j'
    · intro j'
      simpa only [Nat.cast_one, mul_one] using
        replace_column top hne b c E A 1 U t hU entries htop (fun i j => (bound i j).1) cs j'
  have negUpper (i : I) : -w - U/top.card ≤ ∑ j, Y j * (-A i j) := by
    apply redistribute_secures bottom C.y.real C.y.virtual (-w) (U/top.card)
      (fun j i => -A i j) (fun i => -(b i+q)) C.y.virtual_nonneg C.y.virtual_le_one hε
    · intro i'
      have h := extend_col b c E t q w rs cs C.y C.yInside C.yVirtual i'
      simp only [entries, mul_neg, Finset.sum_neg_distrib]
      linarith
    · intro i'
      have h := replace_column bottom hbot (fun j => -c j) (fun i => -b i)
        (fun j i => -E i j) (fun j i => -A i j) 1 U (-q) hU
        (fun j i => by rw [entries]; ring)
        (fun j hj => by linarith [hbottom j hj]) (fun j i => by linarith [(bound i j).2])
        (fun i => by simpa only [neg_ne_zero] using rs i) i'
      simp only [Nat.cast_one, mul_one, hsize] at h
      linarith
  have upper (i : I) : (∑ j, Y j * A i j) ≤ w + U/top.card := by
    have h := negUpper i
    simp only [mul_neg, Finset.sum_neg_distrib] at h
    linarith
  have hN : 0 < (top.card : 𝕜) := by exact_mod_cast hne.card_pos
  have hloss : 2 * (U / (top.card : 𝕜)) ≤ s := by
    have h := (div_le_iff₀ hs).mp hM
    rw [← mul_div_assoc, div_le_iff₀ hN]
    linarith
  exact ⟨X, Y, rfl, rfl, hX, hmX, hY, hmY, lower, upper, fun i j => by
    linarith [lower j, upper i]⟩

#print axioms determined
#print axioms lift_core

end Paper01.Upper.DegreeOne
