import GameAlternative
import IntervalSolver

/-! Empty outer polytopes give trial certificates using only the past sampled
strategies and their vectors of pure response payoffs.  No unknown matrix
entries are needed to choose the weights of either certificate. -/
namespace Paper01.FrontCert

open Finset Upper.IntervalSolver

noncomputable section
variable {T K I J : Type*} [Fintype T] [Fintype K] [Fintype I] [Fintype J]

def Feasible (scores : T → K → ℝ) (v : ℝ) : Prop :=
  ∃ p : Mix K, ∀ t, mean p (scores t) ≤ v

def FeasibleAbove (scores : T → K → ℝ) (v : ℝ) : Prop :=
  ∃ p : Mix K, ∀ t, v ≤ mean p (scores t)

def blend (w : Mix T) (p : T → Mix K) : Mix K :=
  ⟨fun j => ∑ t, w.val t * (p t).val j, by
    constructor
    · exact fun j => sum_nonneg fun t _ => mul_nonneg (w.property.1 t) ((p t).property.1 j)
    · rw [sum_comm]
      simpa only [← mul_sum, fun t => (p t).property.2, mul_one] using w.property.2⟩

theorem mean_blend (w : Mix T) (p : T → Mix K) (f : K → ℝ) :
    mean (blend w p) f = mean w (fun t => mean (p t) f) := by
  simp only [mean, blend, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => mul_assoc _ _ _

private theorem witness [Nonempty T] [Nonempty K] (scores : T → K → ℝ) (v : ℝ)
    (h : ¬ Feasible scores v) : ∃ w : Mix T, ∀ j, v < mean w (fun t => scores t j) := by
  obtain ⟨w, hw, sol⟩ := GameAlternative.row_of_infeasible scores v (by
    rintro ⟨p, hp, obs⟩
    exact h ⟨⟨p,hp⟩,fun t => by simpa [mean, mul_comm] using obs t⟩)
  exact ⟨⟨w,hw⟩,sol⟩

def weights [Nonempty T] [Nonempty K] (scores : T → K → ℝ) (v : ℝ)
    (h : ¬ Feasible scores v) : Mix T := Classical.choose (witness scores v h)

theorem weights_spec [Nonempty T] [Nonempty K] (scores : T → K → ℝ) (v : ℝ)
    (h : ¬ Feasible scores v) (j : K) : v < mean (weights scores v h) (fun t => scores t j) :=
  Classical.choose_spec (witness scores v h) j

omit [Fintype T] in
theorem negate_infeasible {scores : T → K → ℝ} {v : ℝ} (h : ¬ FeasibleAbove scores v) :
    ¬ Feasible (fun t j => - scores t j) (-v) := by
  rintro ⟨p, hp⟩
  refine h ⟨p,fun t => ?_⟩
  have hh := hp t
  simpa [mean, mul_neg, sum_neg_distrib] using hh

def rowCertificate [Nonempty T] [Nonempty J] (p : T → Mix I) (scores : T → J → ℝ) (v : ℝ)
    (h : ¬ Feasible scores v) : Mix I := blend (weights scores v h) p

def colCertificate [Nonempty T] [Nonempty I] (p : T → Mix J) (scores : T → I → ℝ) (v : ℝ)
    (h : ¬ FeasibleAbove scores v) : Mix J :=
  blend (weights (fun t j => - scores t j) (-v) (negate_infeasible h)) p

theorem row_sound [Nonempty T] [Nonempty J] (A : I → J → ℝ) (p : T → Mix I)
    (scores : T → J → ℝ) (v : ℝ) (h : ¬ Feasible scores v)
    (seen : ∀ t j, scores t j = mean (p t) (fun i => A i j)) :
    lower A (rowCertificate p scores v h) v := by
  intro j
  unfold rowCertificate
  rw [mean_blend]
  simpa only [← seen] using (weights_spec scores v h j).le

theorem col_sound [Nonempty T] [Nonempty I] (A : I → J → ℝ) (p : T → Mix J)
    (scores : T → I → ℝ) (v : ℝ) (h : ¬ FeasibleAbove scores v)
    (seen : ∀ t i, scores t i = mean (p t) (A i)) :
    upper A (colCertificate p scores v h) v := by
  intro i
  unfold colCertificate
  rw [mean_blend]
  have hh := (weights_spec (fun t j => - scores t j) (-v) (negate_infeasible h) i).le
  simp only [← seen]
  simpa only [mean, mul_neg, sum_neg_distrib, neg_le_neg_iff] using hh

omit [Fintype T] [Fintype K] in
private theorem indices_of_false (below : (T → K → ℝ) → ℝ → Prop)
    (automatic : ∀ (f : T → K → ℝ) (v : ℝ), IsEmpty T → below f v)
    {f : T → K → ℝ} {v : ℝ} (h : ¬ below f v) : Nonempty T := by
  by_contra empty
  exact h (automatic f v ⟨fun t => empty ⟨t⟩⟩)

omit [Fintype T] in
private theorem feasible_of_empty [Nonempty K] (f : T → K → ℝ) (v : ℝ) (ht : IsEmpty T) :
    Feasible f v := by
  classical
  exact ⟨⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary K)⟩,fun t => (ht.false t).elim⟩

omit [Fintype T] in
private theorem above_of_empty [Nonempty K] (f : T → K → ℝ) (v : ℝ) (ht : IsEmpty T) :
    FeasibleAbove f v := by
  classical
  exact ⟨⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary K)⟩,fun t => (ht.false t).elim⟩

/-- A complete early-exit rule on the publicly observed histories.  The row
score of an old column policy is indexed by pure rows, and the column score
of an old row policy is indexed by pure columns. -/
def reply? [Nonempty I] [Nonempty J] (lo hi : ℝ) (xs : T → Mix I) (ys : T → Mix J)
    (scoresRow : T → I → ℝ) (scoresCol : T → J → ℝ) : Option (Reply I J) := by
  classical
  exact if h : FeasibleAbove scoresRow hi then
    if h' : Feasible scoresCol lo then none else
      letI := indices_of_false Feasible feasible_of_empty h'
      some (.inl (rowCertificate xs scoresCol lo h'))
  else
    letI := indices_of_false FeasibleAbove above_of_empty h
    some (.inr (colCertificate ys scoresRow hi h))

theorem reply_none_iff [Nonempty I] [Nonempty J] (lo hi : ℝ) (xs : T → Mix I) (ys : T → Mix J)
    (scoresRow : T → I → ℝ) (scoresCol : T → J → ℝ) :
    reply? lo hi xs ys scoresRow scoresCol = none ↔
      FeasibleAbove scoresRow hi ∧ Feasible scoresCol lo := by
  classical
  by_cases h : FeasibleAbove scoresRow hi <;> by_cases h' : Feasible scoresCol lo <;>
    simp [reply?,h,h']

def Certified (A : I → J → ℝ) (lo hi : ℝ) : Reply I J → Prop
  | .inl x => lower A x lo
  | .inr y => upper A y hi

theorem reply_sound [Nonempty I] [Nonempty J] (A : I → J → ℝ)
    (lo hi : ℝ) (xs : T → Mix I) (ys : T → Mix J)
    (scoresRow : T → I → ℝ) (scoresCol : T → J → ℝ)
    (seenRow : ∀ t i, scoresRow t i = mean (ys t) (A i))
    (seenCol : ∀ t j, scoresCol t j = mean (xs t) (fun i => A i j))
    {r : Reply I J} (out : reply? lo hi xs ys scoresRow scoresCol = some r) :
    Certified A lo hi r := by
  classical
  by_cases h : FeasibleAbove scoresRow hi
  · by_cases h' : Feasible scoresCol lo
    · simp [reply?,h,h'] at out
    · let := indices_of_false Feasible feasible_of_empty h'
      simp [reply?,h,h'] at out
      subst r
      exact row_sound A xs scoresCol lo h' seenCol
  · let := indices_of_false FeasibleAbove above_of_empty h
    simp [reply?,h] at out
    subst r
    exact col_sound A ys scoresRow hi h seenRow

#print axioms row_sound
#print axioms col_sound
#print axioms reply_none_iff
#print axioms reply_sound

end
end Paper01.FrontCert
