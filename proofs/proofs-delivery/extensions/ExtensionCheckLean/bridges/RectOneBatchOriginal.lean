import DegreeOneCounting
import IntervalSolver

/-! Appendix K.3. The private-tape space and the inputwise success threshold are arbitrary.
Even repeated addresses cost only once in the bound. -/
namespace Paper01.ExtensionCheck.RectOneBatchOriginal
open MeasureTheory Paper01.Adaptive Paper01.Upper
open DegreeOneCounting (ind)
open scoped Classical
noncomputable section
theorem average {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (event : I → Set Ω)
    (hm : ∀ i, MeasurableSet (event i)) (hw : ∀ i, p ≤ μ.real (event i))
    (cost : Ω → ℝ) (hi : Integrable cost μ) {q base : ℝ} (hq : ∫ w, cost w ∂μ ≤ q)
    (hp : ∀ w, ∑ i, ind (w ∈ event i) ≤ base + cost w) :
    p * Fintype.card I ≤ base + q := by
  classical
  let f (i : I) : Ω → ℝ := (event i).indicator 1
  have hf (i : I) : Integrable (f i) μ := (integrable_const (1:ℝ)).indicator (hm i)
  have he (i : I) : ∫ w, f i w ∂μ = μ.real (event i) := integral_indicator_one (hm i)
  calc
    p*Fintype.card I = ∑ _ : I, p := by simp [mul_comm]
    _ ≤ ∑ i, μ.real (event i) := Finset.sum_le_sum fun i _ => hw i
    _ = ∑ i, ∫ w, f i w ∂μ := Finset.sum_congr rfl fun i _ => (he i).symm
    _ = ∫ w, ∑ i, f i w ∂μ := (integral_finsetSum _ fun i _ => hf i).symm
    _ ≤ ∫ w, base + cost w ∂μ := by
      apply integral_mono (integrable_finsetSum _ fun i _ => hf i) ((integrable_const _).add hi)
      intro w
      simpa [f, Set.indicator_apply, ind] using hp w
    _ ≤ base+q := by rw [integral_add (integrable_const _) hi]; simpa using hq


abbrev Cell (m n : ℕ) := Fin m × Fin n
abbrev Matrix (m n : ℕ) := Fin m → Fin n → ℚ

def hidden {m n : ℕ} (base : Bool) (i : Fin m) (j : Fin n) : Matrix m n :=
  fun r c => if r = i ∧ (base = true ∨ c ≠ j) then 1 else 0

theorem binary {m n : ℕ} (k : Bool) (i : Fin m) (j : Fin n) :
    ∀ r c, hidden k i j r c = 0 ∨ hidden k i j r c = 1 := by
  intro r c
  unfold hidden
  split <;> simp

def record {m n : ℕ} (ask : Rule (Cell m n) ℚ) (A : Matrix m n) (t : ℕ) :=
  run ask (fun _ => Function.uncurry A) t

def addresses {C : Type*} (ask : Rule C ℚ) (t : ℕ) : List C :=
  if t = 0 then [] else ask 0 []

theorem missed {m n t : ℕ} (ht : t ≤ 1) (ask : Rule (Cell m n) ℚ)
    (i : Fin m) (j j₀ : Fin n) (h : (i,j) ∉ addresses ask t) :
    record ask (hidden false i j) t = record ask (hidden true i j₀) t := by
  apply run_eq_on_simulated_queries
  intro k hk z hz
  have hzero : k=0 := by omega
  have hone : t=1 := by omega
  subst k t
  have hne : z ≠ (i,j) := by
    intro e
    apply h
    simpa [e, addresses, run] using hz
  change hidden false i j z.1 z.2 = hidden true i j₀ z.1 z.2
  by_cases hi : z.1=i
  · have hj : z.2 ≠ j := fun e => hne (Prod.ext hi e)
    simp [hidden,hi,hj]
  · simp [hidden,hi]

theorem heavy {m n : ℕ} [NeZero m] [NeZero n] (i : Fin m) (j : Fin n)
    (x : IntervalSolver.Mix (Fin m)) (y : IntervalSolver.Mix (Fin n)) (s : ℝ)
    (good : IntervalSolver.fullGap (fun r c => (hidden false i j r c : ℝ)) x y ≤ s) :
    1-s ≤ y.val j := by
  classical
  let A := fun r c => (hidden false i j r c : ℝ)
  have entry (c : Fin n) : A i c = 1 - (if c=j then 1 else 0) := by
    by_cases hc : c=j <;> simp [A,hidden,hc]
  have er : IntervalSolver.mean y (A i) = 1 - y.val j := by
    simp only [IntervalSolver.mean,entry,mul_sub,Finset.sum_sub_distrib,mul_one,y.property.2]
    simp [mul_ite]
  have ec : IntervalSolver.mean x (fun r => A r j) = 0 := by
    have ez (r : Fin m) : A r j = 0 := by simp [A,hidden]
    simp [IntervalSolver.mean,ez]
  have high := Finset.le_sup' (s := Finset.univ) (f := fun r => IntervalSolver.mean y (A r))
    (Finset.mem_univ i)
  have low := Finset.inf'_le (s := Finset.univ)
    (f := fun c => IntervalSolver.mean x (fun r => A r c)) (Finset.mem_univ j)
  rw [er] at high
  rw [ec] at low
  change Finset.univ.sup' _ (fun r => IntervalSolver.mean y (A r)) -
    Finset.univ.inf' _ (fun c => IntervalSolver.mean x (fun r => A r c)) ≤ s at good
  linarith

private theorem count_heavy {n : ℕ} (y : IntervalSolver.Mix (Fin n)) (t : ℝ) (ht : 0<t) :
    (Finset.univ.filter (fun j => t ≤ y.val j)).card ≤ ⌊1/t⌋₊ := by
  classical
  let S := Finset.univ.filter (fun j => t ≤ y.val j)
  have hmass : (S.card : ℝ)*t ≤ 1 := calc
    _ = ∑ _j ∈ S, t := by simp
    _ ≤ ∑ j ∈ S, y.val j := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
    _ ≤ ∑ j, y.val j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => y.property.1 j)
    _ = 1 := y.property.2
  exact Nat.le_floor ((le_div_iff₀ ht).2 hmass)

theorem count {m n : ℕ} (H : Finset (Cell m n)) (good : Cell m n → Prop)
    (y : Fin m → IntervalSolver.Mix (Fin n)) {t : ℝ} (ht : 0<t)
    (force : ∀ z, z ∉ H → good z → t ≤ (y z.1).val z.2) :
    ∑ z, ind (good z) ≤ (m:ℝ) * ⌊1/t⌋₊ + H.card := by
  classical
  have piece (z : Cell m n) : ind (good z) ≤ ind (t ≤ (y z.1).val z.2) + ind (z ∈ H) := by
    by_cases a : z ∈ H <;> by_cases b : good z <;> by_cases c : t ≤ (y z.1).val z.2 <;>
      simp [DegreeOneCounting.ind,a,b,c]
    exact (c (force z a b)).elim
  have hc (i : Fin m) : ∑ j, ind (t ≤ (y i).val j) ≤ (⌊1/t⌋₊ : ℝ) := by
    unfold DegreeOneCounting.ind
    rw [Finset.sum_boole]
    exact_mod_cast count_heavy (y i) t ht
  calc
    _ ≤ ∑ z, (ind (t ≤ (y z.1).val z.2) + ind (z ∈ H)) := Finset.sum_le_sum fun z _ => piece z
    _ ≤ (∑ i, ∑ j, ind (t ≤ (y i).val j)) + H.card := by
      rw [Finset.sum_add_distrib,Fintype.sum_prod_type]
      apply add_le_add (le_refl _)
      simpa using DegreeOneCounting.distinct_hits H.toList
    _ ≤ _ := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
      simpa using add_le_add_right h (H.card : ℝ)

/-- Zero or one batch, and the decoder receives the original adaptive transcript.
The cost bound counts distinct physical cells on all tapes. -/
theorem strategy_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n : ℕ} [NeZero m] [NeZero n] (ask : Ω → Rule (Cell m n) ℚ)
    (row : Ω → Transcript (Cell m n) ℚ → IntervalSolver.Mix (Fin m))
    (col : Ω → Transcript (Cell m n) ℚ → IntervalSolver.Mix (Fin n))
    (t : ℕ) (ht : t ≤ 1) (p s q : ℝ) (hs : s<1)
    (hi : Integrable (fun w => (((addresses (ask w) t).toFinset.card) : ℝ)) μ)
    (hq : ∫ w, (((addresses (ask w) t).toFinset.card) : ℝ) ∂μ ≤ q)
    (win : ∀ A : Matrix m n, (∀ r c, A r c = 0 ∨ A r c = 1) →
      let E := {w | IntervalSolver.fullGap (fun r c => (A r c : ℝ))
        (row w (record (ask w) A t)) (col w (record (ask w) A t)) ≤ s}
      MeasurableSet E ∧ p ≤ μ.real E) :
    p * ((m:ℝ)*n) ≤ (m:ℝ)*⌊1/(1-s)⌋₊ + q := by
  classical
  let event (z : Cell m n) : Set Ω := {w | IntervalSolver.fullGap
    (fun r c => (hidden false z.1 z.2 r c : ℝ))
    (row w (record (ask w) (hidden false z.1 z.2) t))
    (col w (record (ask w) (hidden false z.1 z.2) t)) ≤ s}
  have pf (z : Cell m n) : MeasurableSet (event z) ∧ p ≤ μ.real (event z) :=
    win _ (binary false z.1 z.2)
  have h := average μ p event (fun z => (pf z).1) (fun z => (pf z).2) _ hi hq
    (base := (m:ℝ)*⌊1/(1-s)⌋₊) (by
      intro w
      apply count _ (fun z => w ∈ event z)
        (fun i => col w (record (ask w) (hidden true i 0) t)) (by linarith)
      intro z hz good
      have hg := heavy z.1 z.2 _ _ s good
      change _ ≤ (col w (record (ask w) (hidden false z.1 z.2) t)).val z.2 at hg
      rwa [missed ht (ask w) z.1 z.2 0 (by simpa using hz)] at hg)
  simpa [Cell,Fintype.card_prod] using h

#print axioms strategy_lower
end
end Paper01.ExtensionCheck.RectOneBatchOriginal
