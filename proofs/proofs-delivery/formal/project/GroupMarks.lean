import MarkCounts
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 5. Mark sets may depend arbitrarily on previous observations. On
the uniform sampling good event, each exact-count group has at most a given
fraction marked at the next step. We derive the recurrence from these sets. -/

namespace Paper01.Upper.GroupMarks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Marks at step t are recorded between times t and t+1. -/
def tally (marks : ℕ → Finset ι) : ℕ → ι → ℕ
  | 0, _ => 0
  | t+1, i => tally marks t i + if i ∈ marks t then 1 else 0

def group (marks : ℕ → Finset ι) (t h : ℕ) : Finset ι :=
  Finset.univ.filter fun i => tally marks t i = h

def tail (marks : ℕ → Finset ι) (t h : ℕ) : Finset ι :=
  Finset.univ.filter fun i => h ≤ tally marks t i

theorem tail_update (marks : ℕ → Finset ι) (t h : ℕ) :
    tail marks (t+1) (h+1) = tail marks t (h+1) ∪ (group marks t h ∩ marks t) := by
  apply Finset.ext
  intro i
  simp only [tail, group, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [tally]
  by_cases hi : i ∈ marks t
  · simp [hi]
    omega
  · simp [hi]

/-- This is the uniform, simultaneous per-group sampling conclusion used by
the combinatorial step. It concerns marks in the group before that update. -/
def GoodGroups (marks : ℕ → Finset ι) (T : ℕ) (η : ℝ) : Prop :=
  ∀ t < T, ∀ h : ℕ, (((group marks t h ∩ marks t).card : ℕ) : ℝ)
      ≤ η * (group marks t h).card

/-- A strict empirical mark threshold plus the payoff error event converts
the row-sampling coverage bound for the selected candidate into GoodGroups.
The sets and candidates need not be independent of preceding rounds. -/
theorem good_of_estimates {marks : ℕ → Finset ι} {T : ℕ} {η δ v : ℝ}
    (pay estimate : ℕ → ι → ℝ)
    (coverage : ∀ t < T, ∀ h : ℕ,
      (((group marks t h).filter (fun i => v + 3*δ < pay t i)).card : ℝ)
        ≤ η * (group marks t h).card)
    (accuracy : ∀ t < T, ∀ i, estimate t i ≤ pay t i + δ)
    (mark_threshold : ∀ t < T, ∀ i ∈ marks t, v + 4*δ < estimate t i) :
    GoodGroups marks T η := by
  intro t ht h
  apply le_trans _ (coverage t ht h)
  have sub : group marks t h ∩ marks t ⊆
      (group marks t h).filter (fun i => v + 3*δ < pay t i) := by
    intro i hi
    obtain ⟨old, marked⟩ := Finset.mem_inter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨old, ?_⟩
    linarith [accuracy t ht i, mark_threshold t ht i marked]
  exact_mod_cast Finset.card_le_card sub

theorem recurrence {marks : ℕ → Finset ι} {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (good : GoodGroups marks T η) {t : ℕ} (ht : t < T) (h : ℕ) :
    ((tail marks (t+1) (h+1)).card : ℝ) ≤
      (tail marks t (h+1)).card + η * (tail marks t h).card := by
  have hsub : group marks t h ⊆ tail marks t h := by
    intro i hi
    simpa [tail] using (le_of_eq (by simpa [group] using hi : tally marks t i = h).symm)
  have hcard : ((group marks t h).card : ℝ) ≤ (tail marks t h).card := by
    exact_mod_cast Finset.card_le_card hsub
  rw [tail_update]
  calc
    _ ≤ ((tail marks t (h+1)).card : ℝ) + (group marks t h ∩ marks t).card := by
      exact_mod_cast Finset.card_union_le (tail marks t (h+1)) (group marks t h ∩ marks t)
    _ ≤ _ := add_le_add le_rfl ((good t ht h).trans (mul_le_mul_of_nonneg_left hcard hη))

/-- The binomial count includes all rows that have reached h by time t,
even if they are marked again at later steps. -/
theorem binomial_tail {marks : ℕ → Finset ι} {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (good : GoodGroups marks T η) {t : ℕ} (ht : t ≤ T) (h : ℕ) :
    ((tail marks t h).card : ℝ) ≤ (Fintype.card ι : ℝ) * (t.choose h) * η^h := by
  induction t generalizing h with
  | zero =>
    cases h <;> simp [tail, tally]
  | succ t ih =>
    cases h with
    | zero => simp [tail]
    | succ h =>
      have ht' : t < T := by omega
      calc
        _ ≤ ((tail marks t (h+1)).card : ℝ) + η * (tail marks t h).card :=
          recurrence hη good ht' h
        _ ≤ ((Fintype.card ι : ℝ) * t.choose (h+1) * η^(h+1)) +
            η * ((Fintype.card ι : ℝ) * t.choose h * η^h) :=
          add_le_add (ih ht'.le (h+1)) (mul_le_mul_of_nonneg_left (ih ht'.le h) hη)
        _ = _ := by rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring

/-- Emptiness of the final tail, pointwise in time. -/
theorem no_row_reaches {marks : ℕ → Finset ι} {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (good : GoodGroups marks T η) {t : ℕ} (ht : t ≤ T) (h : ℕ)
    (small : (Fintype.card ι : ℝ) * t.choose h * η^h < 1) (i : ι) :
    tally marks t i < h := by
  by_contra! hi
  have mem : i ∈ tail marks t h := by simpa [tail] using hi
  have nonempty : (tail marks t h).Nonempty := ⟨i, mem⟩
  have one : (1 : ℝ) ≤ (tail marks t h).card := by
    exact_mod_cast Finset.card_pos.mpr nonempty
  exact (not_lt_of_ge one) ((binomial_tail hη good ht h).trans_lt small)

#print axioms binomial_tail
#print axioms no_row_reaches

/-- Actual per-row no-abort guarantee with the exact parameters in §5.
The singleton case is read in full by the paper. -/
theorem section_five_no_abort {n T t : ℕ} {a : ℝ} (hn : 1 < n)
    (hT : 0 < T) (ht : t ≤ T) (ha : 0 < a) (marks : ℕ → Finset (Fin n))
    (good : GoodGroups marks T ((n:ℝ)^(-a)/(T:ℝ))) (i : Fin n) :
    tally marks t i < ⌈1 / a⌉₊ + 1 := by
  have hη : 0 ≤ (n:ℝ)^(-a)/(T:ℝ) := by positivity
  apply no_row_reaches hη good ht _ _ i
  simpa only [Fintype.card_fin] using
    MarkCounts.binomial_lt_one hn hT ht (MarkCounts.cutoff_exponent ha)

#print axioms section_five_no_abort

end Paper01.Upper.GroupMarks

