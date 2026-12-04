import NearModel

/-! Duplicate action zero to extend a board to any larger dimension.
Pushing each mixed strategy along the surjection preserves all payoff
statistics and the original model's success predicates exactly. -/
namespace Paper01.PairPadGame

open Finset HiddenPath.Search NearModel Paper01.ValueQueryModel
open Paper01.Upper Paper01.Upper.IntervalSolver
noncomputable section
variable {n N : ℕ} [NeZero n] [NeZero N]

def project (_h : n ≤ N) (i : Fin N) : Fin n :=
  if h : i.val < n then ⟨i.val,h⟩ else 0

private def incl (h : n ≤ N) (i : Fin n) : Fin N := ⟨i.val,lt_of_lt_of_le i.isLt h⟩

omit [NeZero N] in
@[simp] private theorem project_incl (h : n ≤ N) (i : Fin n) :
    project h (incl h i) = i := by simp [project, incl, i.isLt]

omit [NeZero N] in
theorem project_surjective (h : n ≤ N) : Function.Surjective (project h) :=
  fun i => ⟨incl h i, project_incl h i⟩

def pad (h : n ≤ N) (A : MatrixInput n) : MatrixInput N :=
  fun i j => A (project h i) (project h j)

omit [NeZero N] in
theorem binary (h : n ≤ N) {A : MatrixInput n} (hA : Binary A) : Binary (pad h A) :=
  fun i j => hA (project h i) (project h j)

private def push {a b : ℕ} (f : Fin a → Fin b) (x : Mixed (Fin a)) : Mixed (Fin b) where
  weight i := ∑ j, if f j = i then x.weight j else 0
  nonneg i := sum_nonneg fun j _ => by split <;> simp [x.nonneg]
  total := by rw [sum_comm]; simpa using x.total

private theorem mean_push {a b : ℕ} (f : Fin a → Fin b) (x : Mixed (Fin a)) (g : Fin b → ℝ) :
    HiddenPath.Search.mean (push f x) g = HiddenPath.Search.mean x (fun i => g (f i)) := by
  unfold HiddenPath.Search.mean push
  dsimp only
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private theorem upper_mean_push {a b : ℕ} (f : Fin a → Fin b) (x : Mixed (Fin a)) (g : Fin b → ℝ) :
    IntervalSolver.mean (OutputMatch.upperModelStrategy (push f x)) g =
      IntervalSolver.mean (OutputMatch.upperModelStrategy x) (fun i => g (f i)) :=
  mean_push f x g

def compress (h : n ≤ N) (t : Task) : Output t N → Output t n :=
  match t with
  | .gap | .ordinary => fun z => (push (project h) z.1, push (project h) z.2)
  | .value => id

private theorem sup_project (h : n ≤ N) (f : Fin n → ℝ) :
    univ.sup' univ_nonempty (fun i => f (project h i)) = univ.sup' univ_nonempty f := by
  apply le_antisymm
  · exact sup'_le _ _ fun i _ => le_sup' f (mem_univ (project h i))
  · apply sup'_le
    intro i _
    simpa only [project_incl] using le_sup' (fun z => f (project h z)) (mem_univ (incl h i))

private theorem inf_project (h : n ≤ N) (f : Fin n → ℝ) :
    univ.inf' univ_nonempty (fun i => f (project h i)) = univ.inf' univ_nonempty f := by
  apply le_antisymm
  · apply le_inf'
    intro i _
    simpa only [project_incl] using inf'_le (fun z => f (project h z)) (mem_univ (incl h i))
  · exact le_inf' _ _ fun i _ => inf'_le f (mem_univ (project h i))

omit [NeZero N] in
private theorem value_project (h : n ≤ N) (A : Fin n → Fin n → ℝ) :
    gameValue (fun i j => A (project h i) (project h j)) = gameValue A := by
  unfold gameValue
  congr 1
  ext l
  constructor
  · rintro ⟨x,hx⟩
    let x' := OutputMatch.lowerModelStrategy x
    refine ⟨OutputMatch.upperModelStrategy (push (project h) x'), fun j => ?_⟩
    rw [upper_mean_push]
    simpa [x', OutputMatch.upperModelStrategy, OutputMatch.lowerModelStrategy] using hx (incl h j)
  · rintro ⟨x,hx⟩
    let x' := OutputMatch.lowerModelStrategy x
    refine ⟨OutputMatch.upperModelStrategy (push (incl h) x'), fun j => ?_⟩
    rw [upper_mean_push]
    simpa [x', OutputMatch.upperModelStrategy, OutputMatch.lowerModelStrategy] using hx (project h j)

private theorem gap_project (h : n ≤ N) (A : Fin n → Fin n → ℝ) (x y : Mixed (Fin N)) :
    fullGap (fun i j => A (project h i) (project h j))
      (OutputMatch.upperModelStrategy x) (OutputMatch.upperModelStrategy y) =
    fullGap A (OutputMatch.upperModelStrategy (push (project h) x))
      (OutputMatch.upperModelStrategy (push (project h) y)) := by
  unfold fullGap
  simp only [upper_mean_push]
  exact congrArg₂ (· - ·)
    (sup_project h (fun i => IntervalSolver.mean (OutputMatch.upperModelStrategy y)
      (fun j => A i (project h j))))
    (inf_project h (fun j => IntervalSolver.mean (OutputMatch.upperModelStrategy x)
      (fun i => A (project h i) j)))

omit [NeZero N] in
private theorem ordinary_project (h : n ≤ N) (A : Fin n → Fin n → ℝ) (x y : Mixed (Fin N)) (ε : ℝ) :
    OrdinaryNash (fun i j => A (project h i) (project h j)) x y ε ↔
    OrdinaryNash A (push (project h) x) (push (project h) y) ε := by
  unfold OrdinaryNash
  simp only [mean_push]
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨fun i => by simpa using hr (incl h i), fun j => by simpa using hc (incl h j)⟩
  · rintro ⟨hr,hc⟩
    exact ⟨fun i => hr (project h i), fun j => hc (project h j)⟩

theorem good_iff (h : n ≤ N) (A : MatrixInput n) (ε : ℝ) (t : Task) (z : Output t N) :
    Good (pad h A) ε t z ↔ Good A ε t (compress h t z) := by
  cases t with
  | value =>
    change |(show ℝ from z)-gameValue (fun i j => (A (project h i) (project h j):ℝ))| ≤ ε ↔ _
    rw [value_project h (fun i j => (A i j:ℝ))]
    rfl
  | gap =>
    obtain ⟨x,y⟩ := z
    change fullGap (fun i j => (A (project h i) (project h j):ℝ)) _ _ ≤ ε ↔ _
    rw [gap_project h (fun i j => (A i j:ℝ)) x y]
    rfl
  | ordinary =>
    obtain ⟨x,y⟩ := z
    exact ordinary_project h (fun i j => (A i j:ℝ)) x y ε

#print axioms good_iff
#print axioms binary
end
end Paper01.PairPadGame
