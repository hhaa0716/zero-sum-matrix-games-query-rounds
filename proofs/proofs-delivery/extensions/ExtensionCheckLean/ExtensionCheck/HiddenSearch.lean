import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite form of the one-hidden-edge search bound in Appendix L. -/
namespace Paper01.Graph.HiddenSearch

open Finset

set_option linter.unusedSectionVars false

variable {A : Type*} [DecidableEq A]

/-- The blocks are the *new* candidate cells on the all-negative branch. -/
def Fresh (U : Finset A) : List (Finset A) → Prop
  | [] => True
  | q :: qs => q ⊆ U ∧ Fresh (U \ q) qs

def volume : List (Finset A) → ℕ
  | [] => 0
  | q :: qs => q.card + volume qs

def energy : List (Finset A) → ℝ
  | [] => 0
  | q :: qs => (q.card : ℝ)^2 + energy qs

/-- The whole first hitting block has already been paid. -/
def firstHitCost (x : A) : List (Finset A) → ℕ
  | [] => 0
  | q :: qs => q.card + if x ∈ q then 0 else firstHitCost x qs

/-- Uniform sums before division by the number of candidate positions. -/
def survivalSum (M : ℝ) : List (Finset A) → ℝ
  | [] => 0
  | q :: qs => (q.card : ℝ) * M + survivalSum (M-q.card) qs

theorem volume_le_card {qs : List (Finset A)} {U : Finset A} (hf : Fresh U qs) :
    volume qs ≤ U.card := by
  induction qs generalizing U with
  | nil => simp [volume]
  | cons q qs ih =>
    have h := ih hf.2
    have he := card_sdiff_add_card_eq_card hf.1
    simp [volume]; omega

theorem uniform_survival_sum (qs : List (Finset A)) (U : Finset A) (hf : Fresh U qs) :
    ∑ x ∈ U, (firstHitCost x qs : ℝ) = survivalSum (U.card : ℝ) qs := by
  induction qs generalizing U with
  | nil => simp [firstHitCost, survivalSum]
  | cons q qs ih =>
    have hc : ((U \ q).card : ℝ) = U.card - (q.card : ℝ) := by
      rw [card_sdiff_of_subset hf.1, Nat.cast_sub (card_le_card hf.1)]
    have hsum : (∑ x ∈ U, (if x ∈ q then 0 else (firstHitCost x qs : ℝ))) =
          ∑ x ∈ U \ q, (firstHitCost x qs : ℝ) := by
      calc
        _ = ∑ x ∈ U, if x ∉ q then (firstHitCost x qs : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x ∈ q <;> simp [hx]
        _ = _ := by
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp
    simp only [firstHitCost, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, sum_add_distrib]
    rw [hsum, ih (U \ q) hf.2, hc]
    simp [survivalSum, mul_comm]

theorem survival_identity (qs : List (Finset A)) (M : ℝ) :
    2 * survivalSum M qs = 2*M*(volume qs : ℝ) - (volume qs : ℝ)^2 + energy qs := by
  induction qs generalizing M with
  | nil => simp [survivalSum, volume, energy]
  | cons q qs ih =>
    simp only [survivalSum, volume, energy, Nat.cast_add]
    linarith only [ih (M - q.card), show
      2 * (q.card * M + survivalSum (M - q.card) qs) -
        (2*M*((q.card : ℝ) + volume qs)-((q.card : ℝ) + volume qs)^2 +
        ((q.card : ℝ)^2 + energy qs)) =
        2 * survivalSum (M - q.card) qs -
        (2*(M-q.card)*(volume qs : ℝ) - (volume qs : ℝ)^2 + energy qs) by ring]

private theorem deviations_nonneg (qs : List (Finset A)) (u : ℝ) :
    0 ≤ energy qs - 2*u*(volume qs : ℝ) + (qs.length : ℝ)*u^2 := by
  induction qs with
  | nil => simp [energy, volume]
  | cons q qs ih =>
    simp only [energy, volume, Nat.cast_add, List.length_cons, Nat.cast_one]
    nlinarith [sq_nonneg ((q.card : ℝ) - u)]

theorem batch_variance (qs : List (Finset A)) {b : ℕ} (hb : 0 < b) (hsize : qs.length ≤ b) :
    (volume qs : ℝ)^2 ≤ (b : ℝ) * energy qs := by
  let u := (volume qs : ℝ) / b
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hsize' : (qs.length : ℝ) ≤ b := by exact_mod_cast hsize
  have hmean : (b : ℝ)*u = volume qs := by dsimp [u]; field_simp
  have hv := deviations_nonneg qs u
  have he := mul_le_mul_of_nonneg_right hsize' (sq_nonneg u)
  have hfinal : 0 ≤ energy qs - 2*u*(volume qs : ℝ) + (b : ℝ)*u^2 := by linarith
  have hprod := mul_nonneg hfinal hb'.le
  nlinarith only [hprod, congrArg (fun z : ℝ => (volume qs : ℝ)*z) hmean,
    congrArg (fun z : ℝ => z^2) hmean]

theorem fixed_tape_cost (qs : List (Finset A)) (U : Finset A) (hU : U.Nonempty)
    (hf : Fresh U qs) {b : ℕ} (hb : 0 < b) (hsize : qs.length ≤ b) :
    (((b : ℝ)+1)/(2*b))*(volume qs : ℝ) ≤
      (∑ x ∈ U, (firstHitCost x qs : ℝ)) / U.card := by
  have hM : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : 0 ≤ (volume qs : ℝ) := by positivity
  have h2 : (volume qs : ℝ) ≤ U.card := by exact_mod_cast volume_le_card hf
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr h2)) h1
  have hi := congrArg (fun z : ℝ => (b : ℝ)*z) (survival_identity qs U.card)
  have hv := batch_variance qs hb hsize
  rw [uniform_survival_sum qs U hf]
  field_simp
  nlinarith only [hi, h, hv]

def covered : List (Finset A) → Finset A
  | [] => ∅
  | q :: qs => q ∪ covered qs

theorem card_covered_le (qs : List (Finset A)) : (covered qs).card ≤ volume qs := by
  induction qs with
  | nil => simp [covered, volume]
  | cons q qs ih =>
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih q.card)

theorem mem_covered_iff (x : A) (qs : List (Finset A)) :
    x ∈ covered qs ↔ ∃ q ∈ qs, x ∈ q := by
  induction qs with
  | nil => simp [covered]
  | cons q qs ih => simp [covered, ih]

/-- Off the all-no path's queried cells the output is a single common guess. -/
theorem fixed_tape_success (qs : List (Finset A)) (U : Finset A)
    (guess : A) (out : A → A) (hmiss : ∀ x ∈ U, x ∉ covered qs → out x = guess) :
    (U.filter fun x => out x = x).card ≤ volume qs + 1 := by
  apply (card_le_card (t := insert guess (covered qs)) ?_).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_covered_le qs) 1))
  intro x hx
  obtain ⟨hu, heq⟩ := mem_filter.mp hx
  by_cases hhit : x ∈ covered qs
  · exact mem_insert_of_mem hhit
  · exact mem_insert.mpr (Or.inl (heq.symm.trans (hmiss x hu hhit)))
/-- On each random tape a query rule has this form. The answer to a submitted
batch is the subset of its addresses at which the bit was one. -/
inductive Tree (A : Type*) : ℕ → Type _ where
  | done {b} (guess : A) : Tree A b
  | ask {b} (batch : Finset A) (next : Finset A → Tree A b) : Tree A (b + 1)

def Tree.run {b : ℕ} (t : Tree A b) (x : A) (seen : Finset A) : ℕ × A :=
  match t with
  | .done guess => (0, guess)
  | .ask q next =>
    let tail := (next (if x ∈ q then {x} else ∅)).run x (seen ∪ q)
    ((q \ seen).card + tail.1, tail.2)

def Tree.zeroPath {b : ℕ} (t : Tree A b) (seen : Finset A) : List (Finset A) :=
  match t with
  | .done _ => []
  | .ask q next => (q \ seen) :: (next ∅).zeroPath (seen ∪ q)

def Tree.zeroOutput {b : ℕ} (t : Tree A b) : A :=
  match t with
  | .done guess => guess
  | .ask _ next => (next ∅).zeroOutput

theorem Tree.zeroPath_Fresh [Fintype A] {b : ℕ} (t : Tree A b) (seen : Finset A) :
    Fresh (Finset.univ \ seen) (t.zeroPath seen) := by
  induction t generalizing seen with
  | done => trivial
  | ask q next ih =>
    refine ⟨fun x h => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp h).2⟩, ?_⟩
    have he : (Finset.univ \ seen) \ (q \ seen) = Finset.univ \ (seen ∪ q) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
      tauto
    rw [he]
    exact ih ∅ (seen ∪ q)

theorem Tree.zeroPath_length {b : ℕ} (t : Tree A b) (seen : Finset A) :
    (t.zeroPath seen).length ≤ b := by
  induction t generalizing seen with
  | done => simp [zeroPath]
  | ask q next ih => simpa [zeroPath] using ih ∅ (seen ∪ q)

theorem Tree.zeroPath_fresh {b : ℕ} (t : Tree A b) (seen : Finset A) :
    ∀ q ∈ t.zeroPath seen, Disjoint seen q := by
  induction t generalizing seen with
  | done => simp [zeroPath]
  | ask q next ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | ht
    · exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
    · exact (ih ∅ (seen ∪ q) u ht).mono_left Finset.subset_union_left

theorem Tree.zeroPath_pairwise {b : ℕ} (t : Tree A b) (seen : Finset A) :
    (t.zeroPath seen).Pairwise Disjoint := by
  induction t generalizing seen with
  | done => simp [zeroPath]
  | ask q next ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih ∅ (seen ∪ q)⟩
    intro u hu
    exact ((next ∅).zeroPath_fresh (seen ∪ q) u hu).mono_left
      (Finset.sdiff_subset.trans Finset.subset_union_right)

theorem Tree.firstHitCost_le {b : ℕ} (t : Tree A b) (x : A) (seen : Finset A)
    (hx : x ∉ seen) : firstHitCost x (t.zeroPath seen) ≤ (t.run x seen).1 := by
  induction t generalizing seen with
  | done => simp [zeroPath, firstHitCost, run]
  | ask q next ih =>
    by_cases hq : x ∈ q
    · simp [zeroPath, firstHitCost, run, hq, hx]
    · simpa [zeroPath, firstHitCost, run, hq] using
        ih ∅ (seen ∪ q) (by simp [hx, hq])

theorem Tree.output_of_unread {b : ℕ} (t : Tree A b) (x : A) (seen : Finset A)
    (hx : x ∉ seen) (hm : ∀ q ∈ t.zeroPath seen, x ∉ q) :
    (t.run x seen).2 = t.zeroOutput := by
  induction t generalizing seen with
  | done => rfl
  | ask q next ih =>
    have hq : x ∉ q := fun h => hm _ (List.mem_cons_self) (Finset.mem_sdiff.mpr ⟨h, hx⟩)
    have ht : ∀ u ∈ (next ∅).zeroPath (seen ∪ q), x ∉ u :=
      fun u hu => hm u (List.mem_cons_of_mem _ hu)
    simpa [run, zeroOutput, hq] using ih ∅ (seen ∪ q) (by simp [hx, hq]) ht

/-- The deterministic search lower bound holds for every history-dependent
tree, including early stops and repeated addresses. -/
theorem Tree.fixed_tape_bounds [Fintype A] [Nonempty A] {b : ℕ}
    (hb : 0 < b) (t : Tree A b) :
    (Finset.univ.filter (fun x : A => (t.run x ∅).2 = x)).card ≤
        volume (t.zeroPath ∅) + 1 ∧
      (((b : ℝ)+1)/(2*b))*(volume (t.zeroPath ∅) : ℝ) ≤
        (∑ x : A, ((t.run x ∅).1 : ℝ)) / Fintype.card A := by
  constructor
  · apply fixed_tape_success _ _ t.zeroOutput
    intro x _ hx
    apply t.output_of_unread x ∅ (by simp)
    exact fun q hq h => hx ((mem_covered_iff _ _).2 ⟨q, hq, h⟩)
  · have hf : Fresh (univ : Finset A) (t.zeroPath ∅) := by simpa using t.zeroPath_Fresh ∅
    have hc := fixed_tape_cost _ univ univ_nonempty hf hb (t.zeroPath_length ∅)
    rw [card_univ] at hc
    refine hc.trans (div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity))
    exact_mod_cast t.firstHitCost_le x ∅ (by simp)
open MeasureTheory
open scoped BigOperators

/-- An arbitrary private probability space. The first two pointwise hypotheses are
the all-negative-path count and the finite lower bound for each deterministic
tape. No measurability of the auxiliary inspection count is needed. -/
theorem private_tape_average {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (cost : A → Ω → ℝ) (success : A → Set Ω) (inspected : Ω → ℝ)
    (hc : ∀ i, Integrable (cost i) μ) (hs : ∀ i, MeasurableSet (success i))
    {p factor : ℝ} (hf : 0 ≤ factor)
    (hp : ∀ i, p ≤ μ.real (success i))
    (hguess : ∀ tape, (∑ i, (success i).indicator (fun _ => (1 : ℝ)) tape) ≤
      inspected tape + 1)
    (hcost : ∀ tape, factor * inspected tape ≤ (∑ i, cost i tape) / Fintype.card A) :
    ∃ i, factor * (p * Fintype.card A - 1) ≤ ∫ t, cost i t ∂μ := by
  classical
  let M : ℝ := Fintype.card A
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  let I (i : A) : Ω → ℝ := (success i).indicator (fun _ => 1)
  have hi (i : A) : Integrable (I i) μ := (integrable_const (1 : ℝ)).indicator (hs i)
  have hsint : Integrable (fun t => ∑ i, I i t) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hcint : Integrable (fun t => ∑ i, cost i t) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hc i)
  have htape (t : Ω) : factor * ((∑ i, I i t) - 1) ≤ (∑ i, cost i t) / M :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith [hguess t] : (∑ i, I i t) - 1 ≤ inspected t) hf)
      (hcost t)
  have ha := integral_mono ((hsint.sub (integrable_const (1 : ℝ))).const_mul factor)
    (hcint.div_const M) htape
  rw [integral_const_mul] at ha
  simp only [Pi.sub_apply] at ha
  rw [integral_sub hsint (integrable_const (1 : ℝ)), integral_const,
    integral_div, integral_finsetSum Finset.univ (fun i _ => hi i),
    integral_finsetSum Finset.univ (fun i _ => hc i)] at ha
  simp only [probReal_univ, one_smul] at ha
  have hmass : p * M ≤ ∑ i, ∫ t, I i t ∂μ := by
    calc
      p * M = ∑ _ : A, p := by simp [M, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        simpa [I, integral_indicator_const (μ := μ) (1 : ℝ) (hs i)] using hp i
  obtain ⟨i, _, hiMax⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
    (fun j => ∫ t, cost j t ∂μ)
  have htot : (∑ j, ∫ t, cost j t ∂μ) / M ≤ ∫ t, cost i t ∂μ := by
    apply (div_le_iff₀ hM).2
    calc
      (∑ j, ∫ t, cost j t ∂μ) ≤ ∑ _ : A, ∫ t, cost i t ∂μ := by
        apply Finset.sum_le_sum; intro j hj
        rw [← hiMax]
        exact Finset.le_sup' (fun j => ∫ t, cost j t ∂μ) hj
      _ = _ := by simp [M, mul_comm]
  refine ⟨i, le_trans ?_ (ha.trans htot)⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hmass 1) hf

/-- Arbitrary private random tapes, each with a history-dependent rule of depth
at most b. Uniform success on every hidden position forces this expected cost
on some position. -/
theorem randomized_hidden_search [Fintype A] [Nonempty A]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b : ℕ} (hb : 0 < b) (rules : Ω → Tree A b) (p : ℝ)
    (hc : ∀ x : A, Integrable (fun w => ((rules w).run x ∅).1 : Ω → ℝ) μ)
    (hs : ∀ x : A, MeasurableSet {w | ((rules w).run x ∅).2 = x})
    (hp : ∀ x : A, p ≤ μ.real {w | ((rules w).run x ∅).2 = x}) :
    ∃ x : A, (((b : ℝ) + 1)/(2*b))*(p * Fintype.card A - 1) ≤
      ∫ w, (((rules w).run x ∅).1 : ℝ) ∂μ := by
  classical
  apply private_tape_average μ
    (fun x w => (((rules w).run x ∅).1 : ℝ))
    (fun x => {w | ((rules w).run x ∅).2 = x})
    (fun w => (volume ((rules w).zeroPath ∅) : ℝ)) hc hs (by positivity) hp
  · intro w
    simpa [Set.indicator_apply, Finset.sum_boole] using
      (show (((Finset.univ.filter fun x : A => ((rules w).run x ∅).2 = x).card : ℕ) : ℝ) ≤
        (volume ((rules w).zeroPath ∅) : ℝ) + 1 by
        exact_mod_cast ((rules w).fixed_tape_bounds hb).1)
  · intro w
    exact ((rules w).fixed_tape_bounds hb).2
end Paper01.Graph.HiddenSearch





 
namespace Paper01.Graph.HiddenSearch.ExceptionGraph

variable {R C : Type*} [DecidableEq R] [DecidableEq C]

def bit (publicRows : Finset R) (mark e : R × C) : Bool :=
  decide (e.1 ∈ publicRows ∨ e = mark)

def IsMatching (board : R × C → Bool) (edges : Finset (R × C)) : Prop :=
  (∀ e ∈ edges, board e = true) ∧
    Set.InjOn Prod.fst (edges : Set (R × C)) ∧ Set.InjOn Prod.snd (edges : Set (R × C))

theorem matching_contains_mark (publicRows : Finset R) (x : R × C) (edges : Finset (R × C))
    (hmatch : IsMatching (bit publicRows x) edges) (hlen : publicRows.card < edges.card) :
    x ∈ edges := by
  by_contra hn
  have hmaps : Set.MapsTo Prod.fst (edges : Set (R × C)) (publicRows : Set R) := by
    intro e he
    have h := hmatch.1 e he
    rw [bit, decide_eq_true_eq] at h
    exact h.resolve_right (fun eq => hn (eq ▸ he))
  exact (Nat.not_le_of_lt hlen) (Finset.card_le_card_of_injOn Prod.fst hmaps hmatch.2.1)

/-- Only the reported edges and the published part of the instance enter
this decoder. It has no access to the unknown mark. -/
noncomputable def decode (publicRows : Finset R) {pool : Finset (R × C)} (fallback : ↥pool)
    (edges : Finset (R × C)) : ↥pool := by
  classical
  exact if h : ∃ y : ↥pool, y.1 ∈ edges ∧ y.1.1 ∉ publicRows then h.choose else fallback

theorem decode_correct (publicRows : Finset R) {pool : Finset (R × C)} (fallback x : ↥pool)
    (hx : x.1.1 ∉ publicRows) (edges : Finset (R × C))
    (hmatch : IsMatching (bit publicRows x.1) edges) (hlen : publicRows.card < edges.card) :
    decode publicRows fallback edges = x := by
  have h : ∃ y : ↥pool, y.1 ∈ edges ∧ y.1.1 ∉ publicRows :=
    ⟨x, matching_contains_mark publicRows _ _ hmatch hlen, hx⟩
  rw [decode, dif_pos h]
  apply Subtype.ext
  have hv := hmatch.1 h.choose.1 h.choose_spec.1
  rw [bit, decide_eq_true_eq] at hv
  exact hv.resolve_left h.choose_spec.2

def Maximum (board : R × C → Bool) (edges : Finset (R × C)) : Prop :=
  IsMatching board edges ∧ ∀ w, IsMatching board w → w.card ≤ edges.card

/-- Match all public rows plus the marked row. An injection into the columns
is followed by a transposition to assign the marked row its actual column. -/
theorem exists_large_matching [Fintype C] (publicRows : Finset R) (x : R × C)
    (hx : x.1 ∉ publicRows) (hcols : publicRows.card < Fintype.card C) :
    ∃ w, IsMatching (bit publicRows x) w ∧ w.card = publicRows.card + 1 := by
  classical
  let rows := insert x.1 publicRows
  let marked : ↥rows := ⟨x.1, Finset.mem_insert_self _ _⟩
  have hc : rows.card = publicRows.card + 1 := Finset.card_insert_of_notMem hx
  obtain ⟨f⟩ : Nonempty (↥rows ↪ C) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe, hc]; omega)
  let g := f.trans (Equiv.swap (f marked) x.2).toEmbedding
  have hg : g marked = x.2 := Equiv.swap_apply_left _ _
  let edge : ↥rows ↪ R × C :=
    ⟨fun r => (r.1, g r), fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
  let w := rows.attach.map edge
  have hw {e} (he : e ∈ w) : ∃ r : ↥rows, e = (r.1, g r) := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp he
    exact ⟨r, rfl⟩
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨r, rfl⟩ := hw he
    rw [bit, decide_eq_true_eq]
    rcases Finset.mem_insert.mp r.2 with hr | hr
    · have hz : r = marked := Subtype.ext hr
      subst r
      exact Or.inr (Prod.ext rfl hg)
    · exact Or.inl hr
  · intro e he e' he' h
    obtain ⟨r, rfl⟩ := hw he
    obtain ⟨s, rfl⟩ := hw he'
    have heq : r = s := Subtype.ext h
    rw [heq]
  · intro e he e' he' h
    obtain ⟨r, rfl⟩ := hw he
    obtain ⟨s, rfl⟩ := hw he'
    have heq : r = s := g.injective h
    rw [heq]
  · simpa [w] using hc

theorem maximum_large [Fintype C] (publicRows : Finset R) (x : R × C)
    (hx : x.1 ∉ publicRows) (hcols : publicRows.card < Fintype.card C)
    (edges : Finset (R × C)) (hm : Maximum (bit publicRows x) edges) :
    IsMatching (bit publicRows x) edges ∧ publicRows.card < edges.card := by
  obtain ⟨w, hw, hc⟩ := exists_large_matching publicRows x hx hcols
  have h := hm.2 w hw
  rw [hc] at h
  exact ⟨hm.1, h⟩

inductive GraphTree (Cell : Type*) : ℕ → Type _ where
  | done {b} (edges : Finset Cell) : GraphTree Cell b
  | ask {b} (batch : Finset Cell) (next : Finset Cell → GraphTree Cell b) : GraphTree Cell (b+1)

def GraphTree.run {Cell : Type*} [DecidableEq Cell] {b} (t : GraphTree Cell b)
    (board : Cell → Bool) (seen : Finset Cell) : ℕ × Finset Cell :=
  match t with
  | .done out => (0, out)
  | .ask q next =>
    let tail := (next (q.filter (fun e => board e = true))).run board (seen ∪ q)
    ((q \ seen).card + tail.1, tail.2)

def project (pool q : Finset (R × C)) : Finset ↥pool := q.subtype (· ∈ pool)

def restore (publicRows : Finset R) {pool : Finset (R × C)}
    (q : Finset (R × C)) (positive : Finset ↥pool) : Finset (R × C) :=
  (q.filter fun e => e.1 ∈ publicRows) ∪ positive.image Subtype.val

theorem restore_correct (publicRows : Finset R) {pool : Finset (R × C)} (x : ↥pool)
    (q : Finset (R × C)) :
    restore publicRows q (if x ∈ project pool q then {x} else ∅) =
      q.filter (fun e => bit publicRows x.1 e = true) := by
  ext e
  by_cases hx : x.1 ∈ q <;> by_cases he : e = x.1 <;>
    simp [project, restore, bit, hx, he]

theorem project_union (pool q seen : Finset (R × C)) :
    project pool (seen ∪ q) = project pool seen ∪ project pool q := by
  ext a
  simp [project]

theorem project_cost (pool q seen : Finset (R × C)) :
    (project pool q \ project pool seen).card ≤ (q \ seen).card := by
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro e he
  simpa [project] using he

/-- Each graph batch becomes the single search batch on its candidate cells.
Known answers are reconstructed before calling the original continuation. -/
noncomputable def GraphTree.search (publicRows : Finset R) {pool : Finset (R × C)} (fallback : ↥pool)
    {b : ℕ} (t : GraphTree (R × C) b) : Tree (↥pool) b :=
  match t with
  | .done edges => .done (decode publicRows fallback edges)
  | .ask q next => .ask (project pool q)
      (fun positive => (next (restore publicRows q positive)).search publicRows fallback)

theorem GraphTree.search_run (publicRows : Finset R) {pool : Finset (R × C)} (fallback x : ↥pool)
    {b : ℕ} (t : GraphTree (R × C) b) (seen : Finset (R × C)) :
    let s := (t.search publicRows fallback).run x (project pool seen)
    let g := t.run (bit publicRows x.1) seen
    s.1 ≤ g.1 ∧ s.2 = decode publicRows fallback g.2 := by
  induction t generalizing seen with
  | done => exact ⟨le_rfl, rfl⟩
  | ask q next ih =>
    simp only [search, Tree.run, run, restore_correct, ← project_union]
    have hi := ih (q.filter (fun e => bit publicRows x.1 e = true)) (seen ∪ q)
    exact ⟨Nat.add_le_add (project_cost pool q seen) hi.1, hi.2⟩

def candidateCells [Fintype R] (publicRows : Finset R) (H : Finset C) : Finset (R × C) :=
  (Finset.univ \ publicRows) ×ˢ H

omit [DecidableEq C] in
theorem candidate_count [Fintype R] (publicRows : Finset R) (H : Finset C) :
    (candidateCells publicRows H).card = (Fintype.card R - publicRows.card) * H.card := by
  simp [candidateCells, Finset.card_sdiff_of_subset (Finset.subset_univ _)]

theorem columns [Fintype R] (publicRows : Finset R) (x : R × C) (c : C) :
    Finset.univ.filter (fun r => bit publicRows x (r,c) = true) =
      if c = x.2 then insert x.1 publicRows else publicRows := by
  ext r
  rcases x with ⟨i,j⟩
  by_cases hc : c = j <;> simp [bit, hc, Prod.mk.injEq, or_comm]

theorem input_promise [Fintype R] (publicRows : Finset R) (H : Finset C)
    (x : ↥(candidateCells publicRows H)) :
    let neigh := fun c => Finset.univ.filter (fun r => bit publicRows x.1 (r,c) = true)
    (∀ c, (neigh c).card = publicRows.card ∨ (neigh c).card = publicRows.card + 1) ∧
    (∃ c ∈ H, (neigh c).card = publicRows.card + 1) ∧
    (∃ active : Finset R, active.card = publicRows.card + 1 ∧
      ∀ r c, bit publicRows x.1 (r,c) = true → r ∈ active) := by
  have hrow := (Finset.mem_sdiff.mp (Finset.mem_product.mp x.2).1).2
  have hcol := (Finset.mem_product.mp x.2).2
  have hs := Finset.card_insert_of_notMem hrow
  simp only
  refine ⟨?_, ⟨x.1.2, hcol, ?_⟩, ⟨insert x.1.1 publicRows, hs, ?_⟩⟩
  · intro c
    by_cases he : c = x.1.2 <;> simp [columns, he, hs]
  · simp [columns, hs]
  · rintro r c hr
    rw [bit, decide_eq_true_eq] at hr
    exact hr.elim Finset.mem_insert_of_mem
      (fun he => Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst he)))

theorem graph_to_search [Fintype R] [Fintype C] (publicRows : Finset R) (H : Finset C)
    (hcols : publicRows.card < Fintype.card C) (fallback : ↥(candidateCells publicRows H))
    {b : ℕ} (t : GraphTree (R × C) b) :
    ∃ search : Tree (↥(candidateCells publicRows H)) b, ∀ x,
      let s := search.run x ∅
      let g := t.run (bit publicRows x.1) ∅
      s.1 ≤ g.1 ∧ (Maximum (bit publicRows x.1) g.2 → s.2 = x) := by
  refine ⟨t.search publicRows fallback, fun x => ?_⟩
  have hx : x.1.1 ∉ publicRows := (Finset.mem_sdiff.mp (Finset.mem_product.mp x.2).1).2
  have hproj : project (candidateCells publicRows H) ∅ = ∅ := by ext; simp [project]
  have hs := t.search_run publicRows fallback x ∅
  dsimp only at hs ⊢
  rw [hproj] at hs
  refine ⟨hs.1, fun hm => ?_⟩
  have hl := maximum_large publicRows x.1 hx hcols _ hm
  exact hs.2.trans (decode_correct publicRows fallback x hx _ hl.1 hl.2)

open MeasureTheory Finset

set_option maxHeartbeats 1000000 in
/-- Every tape selects a graph query tree before seeing the unknown entry.
A measurable success event certifies a matching larger than the public row set. -/
theorem randomized_matching_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (publicRows : Finset R) (pool : Finset (R × C))
    (fallback : ↥pool) (hpool : ∀ x : ↥pool, x.val.1 ∉ publicRows)
    {b : ℕ} (hb : 0 < b) (rules : Ω → GraphTree (R × C) b)
    (p : ℝ) (success : ↥pool → Set Ω)
    (hc : ∀ x : ↥pool, Integrable (fun w => ((rules w).run (bit publicRows x.val) ∅).1 : Ω → ℝ) μ)
    (hs : ∀ x, MeasurableSet (success x)) (hp : ∀ x, p ≤ μ.real (success x))
    (hcorrect : ∀ x, ∀ w ∈ success x,
      let edges := ((rules w).run (bit publicRows x.val) ∅).2
      IsMatching (bit publicRows x.val) edges ∧ publicRows.card < edges.card) :
    ∃ x : ↥pool, (((b : ℝ)+1)/(2*b))*(p*pool.card-1) ≤
      ∫ w, (((rules w).run (bit publicRows x.val) ∅).1 : ℝ) ∂μ := by
  classical
  let _ : Nonempty ↥pool := ⟨fallback⟩
  let tree (w : Ω) := (rules w).search publicRows fallback
  have hrun (w : Ω) (x : ↥pool) :
      ((tree w).run x ∅).1 ≤ ((rules w).run (bit publicRows x.val) ∅).1 ∧
      ((tree w).run x ∅).2 = decode publicRows fallback ((rules w).run (bit publicRows x.val) ∅).2 := by
    have he : project pool ∅ = ∅ := by ext; simp [project]
    simpa only [tree, he] using (rules w).search_run publicRows fallback x ∅
  rw [← Fintype.card_coe]
  apply private_tape_average (A := ↥pool) (factor := (((b : ℝ)+1)/(2*b))) (p := p) μ
    (fun x w => (((rules w).run (bit publicRows x.val) ∅).1 : ℝ)) success
    (fun w => (volume ((tree w).zeroPath ∅) : ℝ)) hc hs (by positivity) hp
  · intro w
    let S := Finset.univ.filter fun x : ↥pool => ((tree w).run x ∅).2 = x
    have hle (x : ↥pool) :
        (success x).indicator (fun _ => (1 : ℝ)) w ≤
          if ((tree w).run x ∅).2 = x then 1 else 0 := by
      by_cases h : w ∈ success x
      · obtain ⟨hm, hn⟩ := hcorrect x w h
        have he := (hrun w x).2.trans (decode_correct publicRows fallback x (hpool x) _ hm hn)
        simp [h, he]
      · simp only [Set.indicator_apply, if_neg h]
        split <;> norm_num
    refine (Finset.sum_le_sum (fun x _ => hle x)).trans ?_
    simpa [S, Finset.sum_boole] using
      (show (S.card : ℝ) ≤ (volume ((tree w).zeroPath ∅) : ℝ) + 1 by
        exact_mod_cast ((tree w).fixed_tape_bounds hb).1)
  · intro w
    refine ((tree w).fixed_tape_bounds hb).2.trans
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity))
    exact_mod_cast (hrun w x).1
/-- Finite worst-input lower bound on the paper's hard family. Every algorithm
uses actual adjacency-bit batches and returns edges. The labels and the random
rules are fixed before the unknown extra edge is chosen. -/
theorem appendix_L_matching_lower [Fintype R] [Fintype C] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (publicRows : Finset R) (H : Finset C)
    (hcols : publicRows.card < Fintype.card C) (poolNonempty : (candidateCells publicRows H).Nonempty)
    {b : ℕ} (hb : 0 < b) (rules : Ω → GraphTree (R × C) b) (p : ℝ)
    (hc : ∀ x : ↥(candidateCells publicRows H),
      Integrable (fun w => ((rules w).run (bit publicRows x.val) ∅).1 : Ω → ℝ) μ)
    (hs : ∀ x : ↥(candidateCells publicRows H), MeasurableSet
       {w | Maximum (bit publicRows x.val) (((rules w).run (bit publicRows x.val) ∅).2)})
    (hp : ∀ x : ↥(candidateCells publicRows H), p ≤ μ.real
       {w | Maximum (bit publicRows x.val) (((rules w).run (bit publicRows x.val) ∅).2)}) :
    ∃ x : ↥(candidateCells publicRows H), (((b : ℝ)+1)/(2*b))*
       (p*(((Fintype.card R - publicRows.card) * H.card : ℕ) : ℝ)-1) ≤
        ∫ w, (((rules w).run (bit publicRows x.val) ∅).1 : ℝ) ∂μ := by
  classical
  let pool := candidateCells publicRows H
  let fallback : ↥pool := ⟨poolNonempty.choose, poolNonempty.choose_spec⟩
  have hout (x : ↥pool) : x.val.1 ∉ publicRows :=
    (Finset.mem_sdiff.mp (Finset.mem_product.mp x.property).1).2
  rw [← candidate_count]
  apply randomized_matching_cost μ publicRows pool fallback hout hb rules p _ hc hs hp
  intro x w hw
  exact maximum_large publicRows x.val (hout x) hcols _ hw
end Paper01.Graph.HiddenSearch.ExceptionGraph

#print axioms Paper01.Graph.HiddenSearch.randomized_hidden_search
#print axioms Paper01.Graph.HiddenSearch.ExceptionGraph.appendix_L_matching_lower

