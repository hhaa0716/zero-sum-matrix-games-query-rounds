import SingleLog.CumulativeScan
import SingleLog.FirstHit

/-! The first-hit estimate on the actual cumulative scanner, at its last
rectangle. The only gain assumption is the prefix regret of an awake copy. -/
namespace Paper01.SingleLog.CumulativeBounds
open Finset RectangleRun CumulativeScan
open scoped BigOperators
variable {n T K m : ℕ} {W Y : Type}

def omitted (gain : ℕ → Fin n → ℚ) (i : Fin n) (q : Fin T) (a : ℕ) : ℝ :=
  ((if q.val = a then 0 else gain a i : ℚ) : ℝ)

/-- Cumulative gain charged precisely while the action is retained,
with its specified omitted stage contributing zero. -/
def AwakeBound (kept : ℕ → Finset (Fin n)) (gain : ℕ → Fin n → ℚ) (R : ℝ) : Prop :=
  ∀ i (q : Fin T) k, k ≤ T →
    (∑ a ∈ range k, if i ∈ kept a then omitted gain i q a else 0) ≤ R

private theorem first_hit_on_scan (hT : 0<T) (seed : Finset (Fin n))
    (score : ℕ → Fin n → Fin T → ℚ) (kept : ℕ → Finset (Fin n))
    (gain : ℕ → Fin n → ℚ) (R jump : ℝ) (hR : 0≤R) (hJump : 0≤jump)
    (stored : ∀ k i q, score k i q =
      ∑ a ∈ range k, if q.val = a then 0 else gain a i)
    (retained : ∀ i k, i ∈ kept k ↔ i ∈ seed ∨ ∃ b < k, i ∈ strictViol seed (score (b+1)))
    (bounded : AwakeBound (T:=T) kept gain R)
    (step : ∀ i a, a<T → (gain a i : ℝ) ≤ jump) (i : Fin n) (q : Fin T) :
    FirstHit.score (omitted gain i q) T ≤ jump + 2*R := by
  classical
  have exactScore (k : ℕ) (j : Fin n) (r : Fin T) :
      (score k j r : ℝ) = FirstHit.score (omitted gain j r) k := by
    rw [stored]
    simp only [Rat.cast_sum, FirstHit.score, omitted]
  apply FirstHit.cumulative_bound T hT (i ∈ seed)
    (fun b => i ∈ strictViol seed (score (b+1))) _ R jump hR hJump
  · intro a ha
    by_cases skip : q.val = a
    · simpa only [omitted, if_pos skip, Rat.cast_zero] using hJump
    · simpa only [omitted, if_neg skip] using step i a ha
  · intro a ha quiet
    rw [← exactScore]
    by_contra! above
    obtain ⟨u,huR,hu⟩ := exists_rat_btwn above
    have seedBound (j : Fin n) (hj : j ∈ seed) (r : Fin T) : score (a+1) j r ≤ u := by
      have H := bounded j r (a+1) ha.le
      have keep (b : ℕ) : j ∈ kept b := (retained j b).mpr (Or.inl hj)
      simp only [if_pos (keep _)] at H
      have B : (score (a+1) j r : ℝ) ≤ R := (exactScore _ _ _).trans_le H
      exact_mod_cast B.trans huR.le
    have low := Local.quiet_score seed (score (a+1)) i q u quiet seedBound
    exact (not_le_of_gt hu) (by exact_mod_cast low)
  · simpa only [← retained] using bounded i q T le_rfl

private theorem mean_bounds (hK : 0<K) (f : Fin K → ℚ)
    (hf : ∀ a, 0≤f a ∧ f a≤1) :
    0 ≤ (∑ a, f a)/K ∧ (∑ a, f a)/K ≤ 1 := by
  have hK' : (0:ℚ)<K := by exact_mod_cast hK
  refine ⟨div_nonneg (sum_nonneg fun i _ => (hf i).1) hK'.le, (div_le_iff₀ hK').mpr ?_⟩
  simpa using (sum_le_sum (s:=univ) (g:=fun _ : Fin K => (1:ℚ)) fun i _ => (hf i).2)

variable (L : Local n T K m W Y) (A : Table n)

def rowDelta (a : ℕ) := rowGain (L.selections A a) A
def colDelta (a : ℕ) := colGain (L.selections A a) A
def base (a : Fin T) := baseline (L.selections A a) A

def leastBase (hT : 0<T) : ℚ :=
  univ.inf' ⟨⟨0,hT⟩,mem_univ _⟩ (base L A)
def greatestBase (hT : 0<T) : ℚ :=
  univ.sup' ⟨⟨0,hT⟩,mem_univ _⟩ (base L A)

/-- The two bounds apply to every action and every omitted stage on the
same run. The extrema are taken over the paired payoffs actually selected
on this board. The last stage needs no support scan. -/
theorem cumulative_deviations (hT : 0<T) (hK : 0<K) (hA : ∀ c, 0 ≤ A c ∧ A c ≤ 1)
    {R : ℝ} (hR : 0≤R)
    (rowAwake : AwakeBound (T:=T) (fun a => L.algorithm.rows (L.algorithm.stage A a))
      (rowDelta L A) R)
    (colAwake : AwakeBound (T:=T) (fun a => L.algorithm.cols (L.algorithm.stage A a))
      (colDelta L A) R) (i : Fin n) (q : Fin T) :
    FirstHit.score (omitted (rowDelta L A) i q) T ≤ 1 - (leastBase L A hT : ℝ) + 2*R ∧
    FirstHit.score (omitted (colDelta L A) i q) T ≤ (greatestBase L A hT : ℝ) + 2*R := by
  have lo (a : Fin T) : leastBase L A hT ≤ base L A a := inf'_le _ (mem_univ a)
  have hi (a : Fin T) : base L A a ≤ greatestBase L A hT := le_sup' _ (mem_univ a)
  have base01 (a : Fin T) : 0 ≤ base L A a ∧ base L A a ≤ 1 :=
    mean_bounds hK _ fun z => hA ((L.selections A a).row z, (L.selections A a).col z)
  let first : Fin T := ⟨0,hT⟩
  constructor
  · apply first_hit_on_scan hT (support L.rowSample) (fun a => (L.algorithm.stage A a).rowScore)
      _ _ R _ hR (sub_nonneg.mpr (by exact_mod_cast (lo first).trans (base01 first).2))
      (fun a j r => (L.stage_score A a j r).1) (L.row_retained A) rowAwake _ i q
    intro j a ha
    have b := (mean_bounds hK _ fun z => hA (j,(L.selections A a).col z)).2
    have l := lo ⟨a,ha⟩
    have h : rowDelta L A a j ≤ 1 - leastBase L A hT := sub_le_sub b l
    exact_mod_cast h
  · apply first_hit_on_scan hT (support L.colSample) (fun a => (L.algorithm.stage A a).colScore)
      _ _ R _ hR (by exact_mod_cast (base01 first).1.trans (hi first))
      (fun a j r => (L.stage_score A a j r).2) (L.col_retained A) colAwake _ i q
    intro j a ha
    have b := (mean_bounds hK _ fun z => hA ((L.selections A a).row z,j)).1
    have h : colDelta L A a j ≤ greatestBase L A hT :=
      (sub_le_self _ b).trans (hi ⟨a,ha⟩)
    exact_mod_cast h

#print axioms cumulative_deviations
end Paper01.SingleLog.CumulativeBounds
