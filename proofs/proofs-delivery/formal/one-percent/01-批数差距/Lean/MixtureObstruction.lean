import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Sharpness of estimates obtained by reweighting previously selected phase strategies.
The selected strategies below are valid exact local saddles. Other selections or other
algorithms on the same binary matrix can give strictly better guarantees. -/
namespace Paper01.MixtureObstruction

inductive Row (h : ℕ) where
  | dummy
  | guard
  | candidate (i : Fin h)
deriving DecidableEq

/-- The ordinary column is `none`; each candidate row has one private zero. -/
def payoff {h : ℕ} : Row h → Option (Fin h) → ℝ
  | .dummy, _ => 0
  | .guard, _ => 1
  | .candidate _, none => 1
  | .candidate i, some j => if i = j then 0 else 1

theorem binary {h : ℕ} (r : Row h) (c : Option (Fin h)) :
    payoff r c = 0 ∨ payoff r c = 1 := by
  cases r <;> cases c <;> simp [payoff]
  exact Classical.em _

/-- After the first local saddle on the singleton dummy-by-ordinary rectangle,
exactly the nondummy rows violate, and no column violates. -/
theorem first_marks {h : ℕ} (r : Row h) (c : Option (Fin h)) :
    (0 < payoff r none ↔ r ≠ .dummy) ∧ ¬ payoff .dummy c < 0 := by
  cases r <;> cases c <;> simp [payoff]

/-- At stage i all rows and just the ordinary and earlier private columns are present.
Candidate i and the ordinary column form an exact local saddle of value one. -/
theorem local_saddle {h : ℕ} (i : Fin h) (r : Row h) (c : Option (Fin h))
    (hc : ∀ j, c = some j → j < i) :
    payoff r none ≤ 1 ∧ 1 ≤ payoff (.candidate i) c := by
  constructor
  · rcases binary r none with e | e <;> norm_num [e]
  · cases c with
    | none => norm_num [payoff]
    | some j => simp [payoff, ne_of_gt (hc j rfl)]

/-- Only the next private column violates at a positive stage. -/
theorem subsequent_marks {h : ℕ} (i : Fin h) (r : Row h) (c : Option (Fin h)) :
    (payoff (.candidate i) c < 1 ↔ c = some i) ∧ ¬ 1 < payoff r none := by
  constructor
  · cases c with
    | none => simp [payoff]
    | some j => by_cases e : i = j <;> simp [payoff, e, Ne.symm, eq_comm]
  · rcases binary r none with e | e <;> norm_num [e]

/-- Money earned by mixing the candidate phase rows against a single private column.
The initial dummy phase contributes zero independently of its weight. -/
theorem private_income {h : ℕ} (q : Fin h → ℝ) (i : Fin h) :
    ∑ j, q j * payoff (.candidate j) (some i) = (∑ j, q j) - q i := by
  classical
  have hp (j : Fin h) :
      q j * payoff (.candidate j) (some i) = q j - (if j = i then q j else 0) := by
    by_cases e : j = i <;> simp [payoff, e]
  simp [hp, Finset.sum_sub_distrib]

/-- For any distribution of mass over the h+1 phase rows, guard obtains one against
every output phase column, and some private column leaves an actual gap of at least 1/h. -/
theorem all_phase_mixtures {h : ℕ} (hh : 0 < h) (q : Fin h → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (mass : d + ∑ j, q j = 1) :
    ∃ i : Fin h, 1 / (h : ℝ) ≤
      payoff (.guard : Row h) none -
        (d * payoff .dummy (some i) + ∑ j, q j * payoff (.candidate j) (some i)) := by
  classical
  have : NeZero h := ⟨hh.ne'⟩
  have hR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) < h := by positivity
  have ex : ∃ i : Fin h, 1 / (h : ℝ) ≤ d + q i := by
    by_contra! bad
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin h)).Nonempty)
      (fun j _ => bad j)
    simp [Finset.sum_add_distrib, nsmul_eq_mul, hR0.ne'] at hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hd]
  obtain ⟨i,hi⟩ := ex
  refine ⟨i, ?_⟩
  rw [private_income]
  simp only [payoff, mul_zero, zero_add]
  linarith

/-- Uniform weight on the h candidate rows achieves exactly the asserted guarantee. -/
theorem uniform_attains {h : ℕ} (hh : 0 < h) (c : Option (Fin h)) :
    (∑ j : Fin h, (1 / (h : ℝ)) * payoff (.candidate j) c) =
    if c = none then 1 else 1 - 1 / (h : ℝ) := by
  have hR : (h : ℝ) ≠ 0 := by positivity
  cases c with
  | none => simp [payoff, hR, nsmul_eq_mul]
  | some i => rw [private_income]; simp [hR, nsmul_eq_mul]

#print axioms all_phase_mixtures
#print axioms uniform_attains
end Paper01.MixtureObstruction
