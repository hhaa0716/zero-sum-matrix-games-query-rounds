import StageBudget
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The stateful outer algorithm from §§4 and 7. A successful threshold trial
returns a mixed strategy and a choice of side. The payoff guarantees on the
actual sequence of trial replies imply both specifications for the final pair.
The game value is defined directly as the supremum of row-security levels. -/

namespace Paper01.Upper.IntervalSolver

open Finset
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev Mix (I : Type*) [Fintype I] := stdSimplex ℝ I

def mean (x : Mix I) (f : I → ℝ) : ℝ := ∑ i, x.val i * f i

theorem mean_mono (x : Mix I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    mean x f ≤ mean x g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (x.property.1 i)

@[simp] theorem mean_const (x : Mix I) (a : ℝ) : mean x (fun _ => a) = a := by
  simp [mean, ← sum_mul, x.property.2]

theorem mean_swap (A : I → J → ℝ) (x : Mix I) (y : Mix J) :
    mean x (fun i => mean y (A i)) = mean y (fun j => mean x (fun i => A i j)) := by
  unfold mean
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

def lower (A : I → J → ℝ) (x : Mix I) (l : ℝ) : Prop :=
  ∀ j, l ≤ mean x (fun i => A i j)

def upper (A : I → J → ℝ) (y : Mix J) (u : ℝ) : Prop := ∀ i, mean y (A i) ≤ u

theorem weak_duality {A : I → J → ℝ} {x : Mix I} {y : Mix J} {l u : ℝ}
    (hl : lower A x l) (hu : upper A y u) : l ≤ u := by
  have h₁ : l ≤ mean y (fun j => mean x (fun i => A i j)) := by simpa using mean_mono y hl
  have h₂ : mean x (fun i => mean y (A i)) ≤ u := by simpa using mean_mono x hu
  rw [← mean_swap] at h₁
  exact h₁.trans h₂

/-- The row player's maximin value, given by the supremum of achievable levels. -/
def gameValue (A : I → J → ℝ) := sSup {l : ℝ | ∃ x : Mix I, lower A x l}

theorem bounds_value {A : I → J → ℝ} {x : Mix I} {y : Mix J} {l u : ℝ}
    (hl : lower A x l) (hu : upper A y u) : l ≤ gameValue A ∧ gameValue A ≤ u := by
  have leu : ∀ z ∈ {v : ℝ | ∃ x : Mix I, lower A x v}, z ≤ u := by
    rintro z ⟨x', hz⟩
    exact weak_duality hz hu
  exact ⟨le_csSup ⟨u, leu⟩ ⟨x, hl⟩, csSup_le ⟨l, x, hl⟩ leu⟩

structure State (I J : Type*) [Fintype I] [Fintype J] where
  lo : ℝ
  hi : ℝ
  row : Mix I
  col : Mix J

def width (b : State I J) : ℝ := b.hi - b.lo
def midpoint (b : State I J) : ℝ := (b.lo + b.hi) / 2
def error (b : State I J) : ℝ := width b / 8

def sound (A : I → J → ℝ) (b : State I J) := lower A b.row b.lo ∧ upper A b.col b.hi

def initial (x : Mix I) (y : Mix J) : State I J := ⟨0, 1, x, y⟩

theorem sound_initial {A : I → J → ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (x : Mix I) (y : Mix J) : sound A (initial x y) := by
  constructor
  · intro j
    simpa [initial] using mean_mono x (fun i => (hA i j).1)
  · intro i
    simpa [initial] using mean_mono y (fun j => (hA i j).2)

abbrev Reply (I J : Type*) [Fintype I] [Fintype J] := Sum (Mix I) (Mix J)

def good (A : I → J → ℝ) (b : State I J) : Reply I J → Prop
  | .inl x => lower A x (midpoint b - error b)
  | .inr y => upper A y (midpoint b + error b)

def update (b : State I J) : Reply I J → State I J
  | .inl x => { b with lo := midpoint b - error b, row := x }
  | .inr y => { b with hi := midpoint b + error b, col := y }

theorem update_sound {A : I → J → ℝ} {b : State I J} (hb : sound A b)
    {r : Reply I J} (hg : good A b r) : sound A (update b r) := by
  cases r with
  | inl x => exact ⟨hg, hb.2⟩
  | inr y => exact ⟨hb.1, hg⟩

theorem update_width (b : State I J) (r : Reply I J) :
    width (update b r) = width b * (5/8:ℝ) := by
  cases r <;> simp only [width, update, midpoint, error] <;> ring

/- The proof below only assumes correctness along the visited states. The
trial rule can depend on the stage and on the saved endpoints and strategies. -/
def run (trial : ℕ → State I J → Reply I J) (x : Mix I) (y : Mix J) : ℕ → State I J
  | 0 => initial x y
  | t + 1 => let b := run trial x y t; update b (trial t b)

theorem run_width (trial : ℕ → State I J → Reply I J) (x : Mix I) (y : Mix J) (t : ℕ) :
    width (run trial x y t) = (5/8:ℝ)^t := by
  induction t with
  | zero => simp [run, initial, width]
  | succ t ih => rw [run, update_width, ih, pow_succ]

theorem run_sound {A : I → J → ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (trial : ℕ → State I J → Reply I J) (x : Mix I) (y : Mix J) (T : ℕ)
    (allGood : ∀ t < T, good A (run trial x y t) (trial t (run trial x y t))) :
    sound A (run trial x y T) := by
  induction T with
  | zero => exact sound_initial hA x y
  | succ T ih =>
    exact update_sound (ih (fun t ht => allGood t (Nat.lt_succ_of_lt ht)))
      (allGood T (Nat.lt_succ_self T))

def fullGap [Nonempty I] [Nonempty J] (A : I → J → ℝ) (x : Mix I) (y : Mix J) : ℝ :=
  univ.sup' univ_nonempty (fun i => mean y (A i)) -
    univ.inf' univ_nonempty (fun j => mean x (fun i => A i j))

theorem output_guarantee [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} {b : State I J} {s : ℝ} (hb : sound A b) (hW : width b ≤ s) :
    fullGap A b.row b.col ≤ s ∧ |midpoint b - gameValue A| ≤ s/2 := by
  obtain ⟨hl, hu⟩ := hb
  have h1 : univ.sup' univ_nonempty (fun i => mean b.col (A i)) ≤ b.hi :=
    sup'_le _ _ fun i _ => hu i
  have h2 : b.lo ≤ univ.inf' univ_nonempty (fun j => mean b.row (fun i => A i j)) :=
    le_inf' _ _ fun j _ => hl j
  obtain ⟨h3, h4⟩ := bounds_value hl hu
  dsimp [width] at hW
  constructor
  · unfold fullGap
    linarith
  · unfold midpoint
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem run_correct [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (trial : ℕ → State I J → Reply I J) (x : Mix I) (y : Mix J) (T : ℕ) {s : ℝ}
    (target : (5/8:ℝ)^T ≤ s)
    (allGood : ∀ t < T, good A (run trial x y t) (trial t (run trial x y t))) :
    let b := run trial x y T
    fullGap A b.row b.col ≤ s ∧ |midpoint b - gameValue A| ≤ s/2 := by
  apply output_guarantee (run_sound hA trial x y T allGood)
  rwa [run_width]

/-- Stopping at the first width at most the requested tolerance produces a
single pair and a value estimate satisfying the two paper specifications. -/
theorem stopped_solver [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (trial : ℕ → State I J → Reply I J) (x : Mix I) (y : Mix J) {s : ℝ} (hs : 0 < s)
    (allGood : ∀ t < StageBudget.stages s hs,
      good A (run trial x y t) (trial t (run trial x y t))) :
    let b := run trial x y (StageBudget.stages s hs)
    fullGap A b.row b.col ≤ s ∧ |midpoint b - gameValue A| ≤ s/2 :=
  run_correct hA trial x y _ (StageBudget.stopped hs) allGood

theorem least_stop {s : ℝ} (hs : 0 < s) (trial : ℕ → State I J → Reply I J)
    (x : Mix I) (y : Mix J) :
    width (run trial x y (StageBudget.stages s hs)) ≤ s ∧
    ∀ t < StageBudget.stages s hs, s < width (run trial x y t) := by
  constructor
  · rw [run_width]; exact StageBudget.stopped hs
  · intro t ht
    rw [run_width]
    exact StageBudget.active hs ht

#print axioms stopped_solver

end
end Paper01.Upper.IntervalSolver
