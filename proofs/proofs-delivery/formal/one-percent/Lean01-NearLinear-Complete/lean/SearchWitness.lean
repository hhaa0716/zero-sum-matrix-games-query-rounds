import Relabel
import Mathlib.Data.Real.Basic

/-! Section 8, search rather than estimation: every ordinary approximate
Nash equilibrium in the enabled core must put mass on the terminal row.
The input matrices and the explicit test strategies are rational, but
the unknown equilibrium strategies below may have arbitrary real weights. -/

namespace HiddenPath.Search

open scoped BigOperators

structure Mixed (I : Type) [Fintype I] where
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def mean {I : Type} [Fintype I] (x : Mixed I) (f : I → ℝ) : ℝ :=
  ∑ i, x.weight i * f i

theorem mean_mono {I : Type} [Fintype I] (x : Mixed I) {f g : I → ℝ}
    (h : ∀ i, f i ≤ g i) : mean x f ≤ mean x g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (x.nonneg i))

@[simp] theorem mean_const {I : Type} [Fintype I] (x : Mixed I) (a : ℝ) :
    mean x (fun _ => a) = a := by
  simp [mean, ← Finset.sum_mul, x.total]

theorem mean_swap {I J : Type} [Fintype I] [Fintype J] (x : Mixed I) (y : Mixed J)
    (A : I → J → ℝ) :
    mean x (fun i => mean y (A i)) = mean y (fun j => mean x (fun i => A i j)) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Two pure-deviation inequalities characterize ordinary additive Nash in a
finite zero-sum game; P is the current expected payoff to the row player. -/
def OrdinaryNash {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (x : Mixed I) (y : Mixed J) (s : ℝ) : Prop :=
  let P := mean x (fun i => mean y (A i))
  (∀ i, mean y (A i) ≤ P + s) ∧
  (∀ j, P - s ≤ mean x (fun i => A i j))

/-- An ordinary s-Nash row strategy guarantees v-2s against every
mixed column test when the row player has a strategy securing v. -/
theorem guaranteed_payoff {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℝ) {x : Mixed I} {y : Mixed J} {s v : ℝ}
    (h : OrdinaryNash A x y s) (cert : Mixed I)
    (secures : ∀ j, v ≤ mean cert (fun i => A i j)) (test : Mixed J) :
    v - 2*s ≤ mean x (fun i => mean test (A i)) := by
  let P := mean x (fun i => mean y (A i))
  obtain ⟨row, col⟩ := h
  have h₁ : v ≤ mean y (fun j => mean cert (fun i => A i j)) := by
    simpa using mean_mono y secures
  rw [← mean_swap] at h₁
  have h₂ : mean cert (fun i => mean y (A i)) ≤ P + s := by
    simpa [P] using mean_mono cert row
  have h₃ : P - s ≤ mean test (fun j => mean x (fun i => A i j)) := by
    simpa [P] using mean_mono test col
  rw [← mean_swap] at h₃
  linarith

/-- Cast an exact certificate to a real mixed strategy. -/
def lift {I : Type} [Fintype I] (x : Strategy I) : Mixed I where
  weight i := (x.weight i : ℝ)
  nonneg i := by exact_mod_cast x.nonneg i
  total := by exact_mod_cast x.total

theorem mean_lift {I : Type} [Fintype I] (x : Strategy I) (f : I → ℚ) :
    mean (lift x) (fun i => (f i : ℝ)) = (payoff x f : ℝ) := by
  simp [mean, lift, payoff]

def enabled (m : ℕ) (i : Row m) (j : Col m) : ℝ := (matrix true m i j : ℝ)

def markedUniform (m : ℕ) : Strategy (Col m) :=
  columns (uniformCol m) (uniform_ok m).1 (uniform_ok m).2

/-- A pure row earns a positive signed payoff against the test only at the last row. -/
theorem uniform_test_pure (m : ℕ) (i : Row m) :
    mean (lift (markedUniform m)) (enabled m i) =
      (1 + (if i = last then 1 / (lengthQ m : ℝ) else 0)) / 2 := by
  unfold enabled
  rw [mean_lift]
  change ((payoff (markedUniform m) (fun j => (1 + signed true m i j) / 2) : ℚ) : ℝ) = _
  rw [payoff_norm]
  unfold markedUniform
  rw [nominal_payoff]
  rcases i with _ | (a | (_ | _)) <;> simp [last, uniformCol]

/-- Against uniform marked columns the row payoff is exactly
1/2+x_last/(2k); the row strategy itself need not be rational. -/
theorem uniform_test_mixed (m : ℕ) (x : Mixed (Row m)) :
    mean x (fun i => mean (lift (markedUniform m)) (enabled m i)) =
      1/2 + x.weight last / (2 * (lengthQ m : ℝ)) := by
  simp_rw [uniform_test_pure]
  simp only [mean, mul_div_assoc', mul_add, mul_one, mul_ite, mul_zero,
    ← Finset.sum_div, Finset.sum_add_distrib, x.total]
  simp
  ring

/-- Search-specific terminal mass bound, with Δ=1/[2k(k+1)]. -/
theorem terminal_mass (m : ℕ) (x : Mixed (Row m)) (y : Mixed (Col m))
    (s : ℝ) (hn : OrdinaryNash (enabled m) x y s) :
    2 * (lengthQ m : ℝ) * (1 / (2*(lengthQ m : ℝ)*((lengthQ m : ℝ)+1)) - 2*s)
       ≤ x.weight last := by
  obtain ⟨rcert, _, hr, _⟩ := value_on m
  have rowcert (j : Col m) :
      (((1 + step m) / 2 : ℚ) : ℝ) ≤ mean (lift rcert) (fun i => enabled m i j) := by
    unfold enabled
    rw [mean_lift]
    exact_mod_cast hr j
  have h := guaranteed_payoff (enabled m) hn (lift rcert) rowcert (lift (markedUniform m))
  rw [uniform_test_mixed] at h
  have hk : 0 < (lengthQ m : ℝ) := by unfold lengthQ; positivity
  have hk' : 0 < (lengthQ m : ℝ) + 1 := by positivity
  have hvalue : (((1 + step m) / 2 : ℚ) : ℝ) =
      1/2 + 1/(2*(lengthQ m : ℝ)*((lengthQ m : ℝ)+1)) := by
    push_cast [step]
    field_simp [ne_of_gt hk, ne_of_gt hk']
  rw [hvalue] at h
  have h' : 1/(2*(lengthQ m : ℝ)*((lengthQ m : ℝ)+1)) - 2*s ≤
      x.weight last / (2*(lengthQ m : ℝ)) := by linarith
  simpa [mul_comm] using (le_div_iff₀ (by positivity : 0 < 2*(lengthQ m : ℝ))).mp h'

/-- Sum the probability of every physical label of the same core type. -/
noncomputable def groupBy {I R : Type} [Fintype I] [Fintype R]
    (f : I → R) (x : Mixed I) : Mixed R := by
  classical
  exact {
    weight := fun r => ∑ i, if f i = r then x.weight i else 0
    nonneg := fun r => Finset.sum_nonneg fun i _ => by split_ifs <;> simp [x.nonneg]
    total := by rw [Finset.sum_comm]; simpa using x.total
  }

theorem mean_groupBy {I R : Type} [Fintype I] [Fintype R]
    (f : I → R) (x : Mixed I) (g : R → ℝ) :
    mean (groupBy f x) g = mean x (fun i => g (f i)) := by
  classical
  simp only [mean, groupBy, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem ordinary_groupBy {I J R C : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype C]
    (A : R → C → ℝ) {f : I → R} {g : J → C} (hf : Function.Surjective f)
    (hg : Function.Surjective g) {x : Mixed I} {y : Mixed J} {s : ℝ}
    (hn : OrdinaryNash (fun i j => A (f i) (g j)) x y s) :
    OrdinaryNash A (groupBy f x) (groupBy g y) s := by
  obtain ⟨hr, hc⟩ := hn
  constructor
  · intro r
    obtain ⟨i, rfl⟩ := hf r
    simpa only [mean_groupBy] using hr i
  · intro c
    obtain ⟨j, rfl⟩ := hg c
    simpa only [mean_groupBy] using hc j

/-- The terminal-mass conclusion on the n × n labeled matrix, including
all duplicated ordinary rows and columns. -/
theorem labeled_terminal_mass {m n : ℕ}
    (rowRep : Row m ↪ Fin n) (colRep : Col m ↪ Fin n)
    (x y : Mixed (Fin n)) (s : ℝ)
    (hn : OrdinaryNash
      (fun i j => (HiddenPathRelabel.labeledMatrix true rowRep colRep i j : ℝ)) x y s) :
    2 * (lengthQ m : ℝ) * (1 / (2*(lengthQ m : ℝ)*((lengthQ m : ℝ)+1)) - 2*s)
      ≤ x.weight (rowRep last) := by
  classical
  have h := ordinary_groupBy (enabled m)
    (HiddenPathRelabel.decode_surjective ordinary rowRep)
    (HiddenPathRelabel.decode_surjective (Sum.inr ()) colRep) hn
  have g := terminal_mass m _ _ _ h
  have hlast : (last : Row m) ≠ ordinary := by simp [last, ordinary]
  simpa [groupBy, HiddenPathRelabel.decode_eq_iff_of_ne rowRep hlast] using g

/-- If the terminal label is uniform on the remaining candidates and the
output distribution is fixed, the fraction of candidates that can receive
mass at least a is at most 1/(a⋅number of candidates). -/
theorem heavy_candidate_fraction {I : Type} [Fintype I] (x : Mixed I)
    (remaining : Finset I) (hremaining : remaining.Nonempty)
    {a : ℝ} (ha : 0 < a) :
    ((remaining.filter (fun i => a ≤ x.weight i)).card : ℝ) / remaining.card ≤
      1 / (a * remaining.card) := by
  classical
  let heavy := remaining.filter (fun i => a ≤ x.weight i)
  have bound : (heavy.card : ℝ) * a ≤ 1 := by
    calc
      (heavy.card : ℝ) * a = ∑ _ ∈ heavy, a := by simp
      _ ≤ ∑ i ∈ heavy, x.weight i := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i, x.weight i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => x.nonneg i)
      _ = 1 := x.total
  have hn : 0 < (remaining.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hremaining
  change (heavy.card : ℝ) / remaining.card ≤ 1 / (a * remaining.card)
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ ha).mpr bound) hn.le

end HiddenPath.Search
