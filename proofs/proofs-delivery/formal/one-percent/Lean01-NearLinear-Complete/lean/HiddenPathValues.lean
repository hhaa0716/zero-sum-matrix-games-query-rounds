import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Exact saddle certificates for the two hidden-path matrices of §8.
The path has k = m+1 marked columns and k+1 marked rows. All ordinary
rows are identical, and all ordinary columns are identical, so one
representative of each is displayed here. -/

namespace HiddenPath

open scoped BigOperators

abbrev Row (m : ℕ) := Unit ⊕ (Fin m ⊕ (Unit ⊕ Unit))
abbrev Col (m : ℕ) := Fin (m + 1) ⊕ Unit

def first {m} : Row m := .inl ()
def middle {m} (i : Fin m) : Row m := .inr (.inl i)
def last {m} : Row m := .inr (.inr (.inl ()))
def ordinary {m} : Row m := .inr (.inr (.inr ()))

def mark {m} (j : Fin (m + 1)) (c : Col m) : ℚ := if c = .inl j then 1 else 0

def lengthQ (m : ℕ) : ℚ := (m : ℚ) + 1
def step (m : ℕ) : ℚ := 1 / (lengthQ m * (lengthQ m + 1))

theorem length_pos (m : ℕ) : 0 < lengthQ m := by unfold lengthQ; positivity

def signed (b : Bool) (m : ℕ) (r : Row m) (c : Col m) : ℚ :=
  match r with
  | .inl _ => 1 / lengthQ m - mark 0 c
  | .inr (.inl i) => mark i.castSucc c - mark i.succ c
  | .inr (.inr (.inl _)) => if b then mark (Fin.last m) c else 0
  | .inr (.inr (.inr _)) => 0

def matrix (b : Bool) (m : ℕ) (r : Row m) (c : Col m) : ℚ :=
  (1 + signed b m r c) / 2

/-- The strategy probability against which a pure deviation is tested. -/
structure Strategy (ι : Type) [Fintype ι] where
  weight : ι → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def payoff {ι : Type} [Fintype ι] (p : Strategy ι) (f : ι → ℚ) : ℚ :=
  ∑ i, p.weight i * f i

def HasValue {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℚ) (v : ℚ) : Prop :=
  ∃ (x : Strategy ι) (y : Strategy κ),
    (∀ j, v ≤ payoff x (fun i => A i j)) ∧
    (∀ i, payoff y (A i) ≤ v)

theorem payoff_sub {ι : Type} [Fintype ι] (p : Strategy ι) (f g : ι → ℚ) :
    payoff p (fun i => f i - g i) = payoff p f - payoff p g := by
  simp [payoff, mul_sub, Finset.sum_sub_distrib]

theorem payoff_const {ι : Type} [Fintype ι] (p : Strategy ι) (c : ℚ) :
    payoff p (fun _ => c) = c := by
  simp [payoff, ← Finset.sum_mul, p.total]

theorem payoff_norm {ι : Type} [Fintype ι] (p : Strategy ι) (f : ι → ℚ) :
    payoff p (fun i => (1 + f i) / 2) = (1 + payoff p f) / 2 := by
  simp only [payoff, mul_div_assoc', mul_add, mul_one, ← Finset.sum_div,
    Finset.sum_add_distrib, p.total]

def point {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Strategy ι where
  weight i := if i = i₀ then 1 else 0
  nonneg i := by split <;> norm_num
  total := by simp

theorem payoff_point {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (f : ι → ℚ) :
    payoff (point i₀) f = f i₀ := by classical simp [payoff, point, ite_mul]

/-- Put the specified masses on path columns and the leftover mass outside. -/
def columns {m : ℕ} (w : Fin (m + 1) → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) : Strategy (Col m) where
  weight := Sum.elim w (fun _ => 1 - ∑ i, w i)
  nonneg := by intro i; cases i <;> simp [hw, hs, sub_nonneg]
  total := by simp [Fintype.sum_sum_type]

theorem payoff_mark {m} (w : Fin (m + 1) → ℚ) (hw hs) (j : Fin (m + 1)) :
    payoff (columns w hw hs) (mark j) = w j := by
  classical simp [mark, columns, payoff, mul_ite]

def uniformCol (m : ℕ) : Fin (m + 1) → ℚ := fun _ => 1 / lengthQ m

def falling (m : ℕ) (i : Fin (m + 1)) : ℚ := (lengthQ m - (i.val : ℚ)) * step m

theorem uniform_ok (m : ℕ) :
    (∀ i, 0 ≤ uniformCol m i) ∧ ∑ i, uniformCol m i ≤ 1 := by
  have h := length_pos m
  constructor
  · intro i; simp [uniformCol, le_of_lt h]
  · simp [uniformCol, lengthQ, show (m : ℚ) + 1 ≠ 0 by positivity]

theorem falling_ok (m : ℕ) :
    (∀ i, 0 ≤ falling m i) ∧ ∑ i, falling m i ≤ 1 := by
  have h := length_pos m
  have hs : 0 < step m := by unfold step; positivity
  have bound (i : Fin (m+1)) : (i.val : ℚ) ≤ lengthQ m := by
    unfold lengthQ; exact_mod_cast (Nat.le_of_lt i.isLt)
  constructor
  · intro i; exact mul_nonneg (sub_nonneg.mpr (bound i)) hs.le
  · calc
      ∑ i, falling m i ≤ ∑ _ : Fin (m+1), lengthQ m * step m := by
        apply Finset.sum_le_sum; intro i hi
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hs.le
      _ ≤ 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        change lengthQ m * (lengthQ m * step m) ≤ 1
        unfold step
        field_simp; nlinarith

theorem nominal_payoff {m} (w : Fin (m+1) → ℚ) (hw hs) (b : Bool) :
    (∀ r, payoff (columns w hw hs) (signed b m r) =
      match r with
      | .inl _ => 1 / lengthQ m - w 0
      | .inr (.inl i) => w i.castSucc - w i.succ
      | .inr (.inr (.inl _)) => if b then w (Fin.last m) else 0
      | .inr (.inr (.inr _)) => 0) := by
  intro r
  rcases r with _ | (i | (_ | _))
  · change payoff _ (fun c => (1 / lengthQ m) - mark 0 c) = _
    rw [payoff_sub, payoff_const, payoff_mark]
  · change payoff _ (fun c => mark i.castSucc c - mark i.succ c) = _
    rw [payoff_sub, payoff_mark, payoff_mark]
  · cases b
    · exact payoff_const _ 0
    · exact payoff_mark _ _ _ _
  · exact payoff_const _ 0

def activeRow (m : ℕ) : Row m → ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0)))

def uniformRow (m : ℕ) : Strategy (Row m) where
  weight i := activeRow m i / (lengthQ m + 1)
  nonneg := by
    intro i; have h := length_pos m
    rcases i with _ | (i | (_ | _)) <;> simp [activeRow] <;> positivity
  total := by
    simp [Fintype.sum_sum_type, activeRow, lengthQ]
    field_simp; ring

theorem row_signed (m : ℕ) (c : Col m) :
    payoff (uniformRow m) (fun i => signed true m i c) = step m := by
  have tel : mark 0 c + (∑ i : Fin m, mark i.succ c) =
      (∑ i : Fin m, mark i.castSucc c) + mark (Fin.last m) c :=
    (Fin.sum_univ_succ (fun i => mark i c)).symm.trans
      (Fin.sum_univ_castSucc (fun i => mark i c))
  have h := length_pos m
  simp [payoff, Fintype.sum_sum_type, uniformRow, activeRow, signed,
    mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold step
  field_simp; nlinarith

/-- Off: ordinary row against the uniform distribution on the k marked columns. -/
theorem value_off (m : ℕ) : HasValue (matrix false m) (1 / 2) := by
  let w := uniformCol m
  have hw := (uniform_ok m).1
  have hs := (uniform_ok m).2
  refine ⟨point ordinary, columns w hw hs, ?_, ?_⟩
  · intro j; simp [payoff_point, matrix, ordinary, signed]
  · intro i; unfold matrix; rw [payoff_norm, nominal_payoff]
    rcases i with _ | (i | (_ | _)) <;> simp [w, uniformCol]

/-- On: uniform marked rows against linearly decreasing marked-column weights. -/
theorem value_on (m : ℕ) : HasValue (matrix true m) ((1 + step m) / 2) := by
  have h := length_pos m
  have hstep : 0 < step m := by unfold step; positivity
  have hw := (falling_ok m).1
  have hs := (falling_ok m).2
  refine ⟨uniformRow m, columns (falling m) hw hs, ?_, ?_⟩
  · intro j; unfold matrix; rw [payoff_norm, row_signed]
  · intro i; unfold matrix; rw [payoff_norm, nominal_payoff]
    rcases i with _ | (i | (_ | _))
    · simp [falling, step]; field_simp; nlinarith
    · simp [falling, Fin.val_succ]; linarith
    · simp [falling, lengthQ]
    · simp; linarith

/-- Exact value separation for every path length k=m+1. -/
theorem exact_gap (m : ℕ) :
    HasValue (matrix false m) (1 / 2) ∧
    HasValue (matrix true m) ((1 + step m) / 2) ∧
    (1 + step m) / 2 - 1 / 2 = 1 / (2 * lengthQ m * (lengthQ m + 1)) := by
  refine ⟨value_off m, value_on m, ?_⟩
  have h := length_pos m
  unfold step
  field_simp
  ring

/-- A real strategy places no rationality restriction on the opponent's weights. -/
structure RealStrategy (ι : Type) [Fintype ι] where
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def Strategy.toReal {ι : Type} [Fintype ι] (p : Strategy ι) : RealStrategy ι where
  weight i := (p.weight i : ℝ)
  nonneg i := by exact_mod_cast p.nonneg i
  total := by exact_mod_cast p.total

/-- The expected normalized payoff under independent real mixing. -/
noncomputable def realPayoff {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℚ) (x : RealStrategy ι) (y : RealStrategy κ) : ℝ :=
  ∑ i, x.weight i * ∑ j, y.weight j * (A i j : ℝ)

theorem realPayoff_swap {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℚ) (x : RealStrategy ι) (y : RealStrategy κ) :
    realPayoff A x y = ∑ j, y.weight j * ∑ i, x.weight i * (A i j : ℝ) := by
  simp only [realPayoff, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- Pure-action saddle bounds on rational witnesses imply bounds against
all real mixed deviations, and equality at the witness pair. -/
theorem real_saddle_of_hasValue {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : ι → κ → ℚ} {v : ℚ} (h : HasValue A v) :
    ∃ (x : Strategy ι) (y : Strategy κ),
      (∀ y' : RealStrategy κ, (v : ℝ) ≤ realPayoff A x.toReal y') ∧
      (∀ x' : RealStrategy ι, realPayoff A x' y.toReal ≤ (v : ℝ)) ∧
      realPayoff A x.toReal y.toReal = (v : ℝ) := by
  obtain ⟨x, y, hx, hy⟩ := h
  have lower (y' : RealStrategy κ) : (v : ℝ) ≤ realPayoff A x.toReal y' := by
    rw [realPayoff_swap]
    calc
      (v : ℝ) = ∑ j, y'.weight j * (v : ℝ) := by rw [← Finset.sum_mul, y'.total, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (y'.nonneg j)
        change (v : ℝ) ≤ ∑ i, (x.weight i : ℝ) * (A i j : ℝ)
        exact_mod_cast hx j
  have upper (x' : RealStrategy ι) : realPayoff A x' y.toReal ≤ (v : ℝ) := by
    calc
      realPayoff A x' y.toReal ≤ ∑ i, x'.weight i * (v : ℝ) := by
        unfold realPayoff
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (x'.nonneg i)
        change (∑ j, (y.weight j : ℝ) * (A i j : ℝ)) ≤ (v : ℝ)
        exact_mod_cast hy i
      _ = _ := by rw [← Finset.sum_mul, x'.total, one_mul]
  exact ⟨x, y, lower, upper, le_antisymm (upper x.toReal) (lower y.toReal)⟩

/-- A rational saddle certificate determines a unique numerical game value. -/
theorem value_unique {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → κ → ℚ}
    {v w : ℚ} (hv : HasValue A v) (hw : HasValue A w) : v = w := by
  obtain ⟨x, y, hx, hy, _⟩ := real_saddle_of_hasValue hv
  obtain ⟨x', y', hx', hy', _⟩ := real_saddle_of_hasValue hw
  have h₁ := (hx y'.toReal).trans (hy' x.toReal)
  have h₂ := (hx' y.toReal).trans (hy x'.toReal)
  exact_mod_cast le_antisymm h₁ h₂

/-- The normalized entries obey the game's promised reward bounds. -/
theorem matrix_mem_unit (b : Bool) (m : ℕ) (r : Row m) (c : Col m) :
    0 ≤ matrix b m r c ∧ matrix b m r c ≤ 1 := by
  have h := length_pos m
  have hk : 1 ≤ lengthQ m := by unfold lengthQ; linarith [Nat.cast_nonneg (α := ℚ) m]
  have hfrac : 1 / lengthQ m ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have hn : 0 ≤ 1 / lengthQ m := by positivity
  have hm (j : Fin (m+1)) : 0 ≤ mark j c ∧ mark j c ≤ 1 := by
    unfold mark; split <;> norm_num
  unfold matrix
  rcases r with _ | (i | (_ | _))
  · simp only [signed]; constructor <;> linarith [(hm 0).1, (hm 0).2]
  · simp only [signed]
    constructor <;> linarith [(hm i.castSucc).1, (hm i.castSucc).2, (hm i.succ).1, (hm i.succ).2]
  · cases b <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, add_zero]
    · norm_num
    · constructor <;> linarith [(hm (Fin.last m)).1, (hm (Fin.last m)).2]
  · norm_num [signed]

def baseline (m : ℕ) (r : Row m) : ℚ :=
  match r with
  | .inl _ => 1 / lengthQ m
  | .inr _ => 0

/-- Possible exceptional columns of a row, including the optional final edge. -/
def rowSupport (m : ℕ) : Row m → Finset (Col m)
  | .inl _ => {.inl 0}
  | .inr (.inl i) => {.inl i.castSucc, .inl i.succ}
  | .inr (.inr (.inl _)) => {.inl (Fin.last m)}
  | .inr (.inr (.inr _)) => ∅

/-- The two candidate endpoints of a marked column. -/
def edgeTail {m} (j : Fin (m + 1)) : Row m := Fin.cases first middle j
def edgeHead {m} (j : Fin (m + 1)) : Row m := Fin.lastCases last middle j

def colSupport (m : ℕ) : Col m → Finset (Row m)
  | .inl j => {edgeTail j, edgeHead j}
  | .inr _ => ∅

private theorem pair_card_le_two {α : Type} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 := by
  calc
    _ ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp

theorem rowSupport_card (m) (r : Row m) : (rowSupport m r).card ≤ 2 := by
  rcases r with _ | (i | (_ | _))
  · simp [rowSupport]
  · exact pair_card_le_two _ _
  · simp [rowSupport]
  · simp [rowSupport]

theorem colSupport_card (m) (c : Col m) : (colSupport m c).card ≤ 2 := by
  cases c with
  | inl j => exact pair_card_le_two _ _
  | inr u => simp [colSupport]

theorem outside_rowSupport (b : Bool) (m : ℕ) (r : Row m) (c : Col m)
    (hr : c ∉ rowSupport m r) : signed b m r c = baseline m r := by
  rcases r with _ | (i | (_ | _))
  · simp [rowSupport] at hr; simp [signed, baseline, mark, hr]
  · simp [rowSupport] at hr; simp [signed, baseline, mark, hr.1, hr.2]
  · simp [rowSupport] at hr; simp [signed, baseline, mark, hr]
  · rfl

theorem outside_colSupport (b : Bool) (m : ℕ) (r : Row m) (c : Col m)
    (hc : r ∉ colSupport m c) : signed b m r c = baseline m r := by
  cases c with
  | inr u =>
    rcases r with _ | (i | (_ | _)) <;> simp [signed, baseline, mark]
  | inl j =>
    simp only [colSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rcases r with u | (i | (u | u))
    · have hj : j ≠ 0 := by
        intro e; subst j; cases u; exact hc.1 rfl
      simp [signed, baseline, mark, hj]
    · have ha : j ≠ i.castSucc := by
        intro e; subst j; apply hc.2; simp [edgeHead, middle]
      have hz : j ≠ i.succ := by
        intro e; subst j; apply hc.1; simp [edgeTail, middle]
      simp [signed, baseline, mark, ha, hz]
    · have hj : j ≠ Fin.last m := by
        intro e; subst j; cases u; apply hc.2; simp [edgeHead, last]
      simp [signed, baseline, mark, hj]
    · rfl

/-- Each row and each column has at most two possible exceptional entries
relative to the row-only baseline. -/
theorem degree_two (b : Bool) (m : ℕ) :
    (∀ r, ∃ S : Finset (Col m), S.card ≤ 2 ∧
      ∀ c ∉ S, matrix b m r c = (1 + baseline m r) / 2) ∧
    (∀ c, ∃ S : Finset (Row m), S.card ≤ 2 ∧
      ∀ r ∉ S, matrix b m r c = (1 + baseline m r) / 2) := by
  constructor
  · intro r
    exact ⟨rowSupport m r, rowSupport_card m r, fun c h => by
      rw [matrix, outside_rowSupport b m r c h]⟩
  · intro c
    exact ⟨colSupport m c, colSupport_card m c, fun r h => by
      rw [matrix, outside_colSupport b m r c h]⟩

end HiddenPath
