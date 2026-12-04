import SparseMatching
import CoinAveraging

/-! Finite hidden-input counting for arbitrary private random tapes in one batch.
The list of cell queries is shared by all inputs at each fixed tape. -/
namespace Paper01.Upper.DegreeOneCounting
open MeasureTheory HiddenPath.Search
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open scoped BigOperators Classical

noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

theorem average {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (event : I → Set Ω)
    (hm : ∀ i, MeasurableSet (event i)) (hw : ∀ i, (2/3:ℝ) ≤ μ.real (event i))
    (cost : Ω → ℝ) (hi : Integrable cost μ) {q base : ℝ} (hq : ∫ w, cost w ∂μ ≤ q)
    (hp : ∀ w, ∑ i, ind (w ∈ event i) ≤ base + cost w) :
    (2/3:ℝ) * Fintype.card I ≤ base + q := by
  classical
  let f (i : I) : Ω → ℝ := (event i).indicator 1
  have hf (i : I) : Integrable (f i) μ := (integrable_const (1:ℝ)).indicator (hm i)
  have he (i : I) : ∫ w, f i w ∂μ = μ.real (event i) := integral_indicator_one (hm i)
  calc
    (2/3:ℝ)*Fintype.card I = ∑ _ : I, (2/3:ℝ) := by simp [mul_comm]
    _ ≤ ∑ i, μ.real (event i) := Finset.sum_le_sum fun i _ => hw i
    _ = ∑ i, ∫ w, f i w ∂μ := Finset.sum_congr rfl fun i _ => (he i).symm
    _ = ∫ w, ∑ i, f i w ∂μ := (integral_finsetSum _ fun i _ => hf i).symm
    _ ≤ ∫ w, base + cost w ∂μ := by
      apply integral_mono (integrable_finsetSum _ fun i _ => hf i) ((integrable_const _).add hi)
      intro w
      simpa [f, Set.indicator_apply, ind] using hp w
    _ ≤ base+q := by rw [integral_add (integrable_const _) hi]; simpa using hq

theorem distinct_hits {I : Type*} [Fintype I] [DecidableEq I] (qs : List I) :
    ∑ i, ind (i ∈ qs) ≤ qs.length := by
  classical
  have h : ∑ i : I, ind (i ∈ qs) = (qs.toFinset.card : ℝ) := by
    have eqs : Finset.univ.filter (fun i : I => i ∈ qs) = qs.toFinset := by ext i; simp
    calc
      _ = ∑ i : I, (if i ∈ qs then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ qs <;> simp [ind,h]
      _ = _ := (Finset.sum_boole (R := ℝ) (fun i : I => i ∈ qs) Finset.univ).trans
        (congrArg (fun s : Finset I => (s.card:ℝ)) eqs)
  rw [h]
  exact_mod_cast List.toFinset_card_le qs

theorem search_count {n : ℕ} (qs : List (Cell n)) (success : Cell n → Prop)
    (y : Fin n → Mixed (Fin n)) {t : ℝ} (ht : 0 < t)
    (force : ∀ z, z ∉ qs → success z → t ≤ (y z.1).weight z.2) :
    ∑ z, ind (success z) ≤ (n:ℝ)/t + qs.length := by
  classical
  have piece (z : Cell n) : ind (success z) ≤ (y z.1).weight z.2/t + ind (z ∈ qs) := by
    have hn : 0 ≤ (y z.1).weight z.2/t := div_nonneg ((y z.1).nonneg _) ht.le
    by_cases hit : z ∈ qs
    · simpa [ind, hit] using (show ind (success z) ≤ (y z.1).weight z.2/t+1 by linarith [ind_le_one (success z)])
    by_cases h : success z
    · have hh := (le_div_iff₀ ht).2 (by simpa using force z hit h : 1*t ≤ (y z.1).weight z.2)
      simpa [ind, hit, h] using hh
    · simpa [ind, hit, h] using hn
  have mass : ∑ z : Cell n, (y z.1).weight z.2/t = (n:ℝ)/t := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.sum_div, Mixed.total]
    exact (div_eq_mul_inv _ _).symm
  calc
    _ ≤ ∑ z, ((y z.1).weight z.2/t + ind (z ∈ qs)) := Finset.sum_le_sum fun z _ => piece z
    _ ≤ _ := by rw [Finset.sum_add_distrib, mass]; linarith [distinct_hits qs]

theorem value_count {n : ℕ} (qs : List (Cell n)) (success : Bool × Cell n → Prop)
    (exclude : ∀ z, z ∉ qs → success (false,z) → ¬success (true,z)) :
    ∑ u, ind (success u) ≤ (n:ℝ)^2 + qs.length := by
  classical
  have piece (z : Cell n) : ind (success (false,z)) + ind (success (true,z)) ≤ 1+ind (z∈qs) := by
    by_cases hit : z ∈ qs
    · have a := ind_le_one (success (false,z)); have b := ind_le_one (success (true,z))
      simpa [ind, hit] using (show ind (success (false,z))+ind (success (true,z)) ≤ 1+1 by linarith)
    by_cases h : success (false,z)
    · simp [ind, hit, h, exclude z hit h]
    · simpa [ind, hit, h] using ind_le_one (success (true,z))
  calc
    _ = ∑ z : Cell n, (ind (success (false,z)) + ind (success (true,z))) := by
      simp [Fintype.sum_prod_type, Finset.sum_add_distrib, add_comm]
    _ ≤ ∑ z : Cell n, (1+ind (z∈qs)) := Finset.sum_le_sum fun z _ => piece z
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simpa [pow_two] using add_le_add_left (distinct_hits qs) ((n:ℝ)*n)

def positions {Ω : Type*} {n : ℕ} (ask : Ω → Rule (Cell n) ℚ) (B : ℕ) (w : Ω) :=
  if B = 0 then [] else ask w 0 []

theorem cost_eq {Ω : Type*} {n : ℕ} (ask : Ω → Rule (Cell n) ℚ) {B : ℕ} (hB : B≤1)
    (w : Ω) (A : MatrixInput n) : queryCount (observe ask B A w) = (positions ask B w).length := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with rfl | rfl <;> simp [positions, observe, run, queryCount]

theorem miss_eq {Ω : Type*} {n : ℕ} (ask : Ω → Rule (Cell n) ℚ) {B : ℕ} (hB : B≤1)
    (w : Ω) {A D : MatrixInput n}
    (agree : ∀ p ∈ positions ask B w, A p.1 p.2 = D p.1 p.2) :
    observe ask B A w = observe ask B D w := by
  apply run_eq_on_simulated_queries
  intro t ht z hz
  have ht0 : t = 0 := by omega
  have hb1 : B = 1 := by omega
  subst t B
  apply agree z
  simpa [positions, run] using hz

#print axioms search_count
#print axioms value_count
#print axioms average
end Paper01.Upper.DegreeOneCounting


