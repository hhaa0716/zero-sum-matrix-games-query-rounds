import FrontHistory
import GapEntropyPath
import GapNoise

/-! Entropy centers of the actual empirical cut vectors. If one side's
feasible region becomes empty, its last nonempty domain is kept. This
also gives a support-valid center sequence on unsuccessful random paths. -/
noncomputable section
open scoped BigOperators
open Finset
namespace Paper01.GapExecCenter
open Paper01.Upper Paper01.Upper.IntervalSolver DensePotential
variable {n : ℕ}

abbrev raw (s : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) := feasible s (range t) b

theorem raw_zero (s : ℕ → Fin n → ℝ) (b : ℝ) : raw s 0 b = stdSimplex ℝ (Fin n) := by
  ext z
  simp [raw, feasible]

theorem raw_anti (s : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) :
    raw s (t+1) b ⊆ raw s t b :=
  fun _ hz => ⟨hz.1, fun i hi => hz.2 i (range_mono (Nat.le_succ t) hi)⟩

theorem raw_congr {A B : ℕ → Fin n → ℝ} {t : ℕ} {b : ℝ}
    (h : ∀ i<t, A i = B i) : raw A t b = raw B t b := by
  ext z
  constructor <;> intro hz <;> refine ⟨hz.1,fun i hi => ?_⟩
  · rw [← h i (mem_range.mp hi)]; exact hz.2 i hi
  · rw [h i (mem_range.mp hi)]; exact hz.2 i hi

theorem raw_compact (s : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) : IsCompact (raw s t b) := by
  apply (isCompact_stdSimplex ℝ (Fin n)).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)

theorem raw_convex (s : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) : Convex ℝ (raw s t b) := by
  intro p hp q hq c d hc hd hcd
  refine ⟨convex_stdSimplex ℝ _ hp.1 hq.1 hc hd hcd, ?_⟩
  intro i hi
  have ea : ∑ j, s i j * (c • p + d • q) j =
      c * ∑ j, s i j * p j + d * ∑ j, s i j * q j := by
    rw [mul_sum, mul_sum, ←sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [ea]
  calc _ ≤ c*b + d*b := add_le_add (mul_le_mul_of_nonneg_left (hp.2 i hi) hc)
            (mul_le_mul_of_nonneg_left (hq.2 i hi) hd)
       _ = b := by rw [←add_mul,hcd,one_mul]

/-- Freeze the last nonempty region after this side becomes infeasible. -/
def domain (s : ℕ → Fin n → ℝ) (b : ℝ) : ℕ → Set (Fin n → ℝ)
  | 0 => stdSimplex ℝ (Fin n)
  | t+1 => by
    classical
    exact if (raw s (t+1) b).Nonempty then raw s (t+1) b else domain s b t

theorem domain_eq_of_nonempty {s : ℕ → Fin n → ℝ} {t : ℕ} {b : ℝ}
    (hne : (raw s t b).Nonempty) : domain s b t = raw s t b := by
  cases t with
  | zero => exact (raw_zero s b).symm
  | succ t => simp [domain,hne]

theorem raw_subset_domain (s : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) :
    raw s t b ⊆ domain s b t := by
  intro p hp
  rwa [domain_eq_of_nonempty (Set.nonempty_of_mem hp)]

theorem domain_anti (s : ℕ → Fin n → ℝ) (b : ℝ) (t : ℕ) :
    domain s b (t+1) ⊆ domain s b t := by
  classical
  by_cases h : (raw s (t+1) b).Nonempty
  · rw [domain_eq_of_nonempty h]
    exact Set.Subset.trans (raw_anti s t b) (raw_subset_domain s t b)
  · simp [domain,h]

theorem domain_sub_simplex (s : ℕ → Fin n → ℝ) (b : ℝ) (t : ℕ) :
    domain s b t ⊆ stdSimplex ℝ (Fin n) := by
  induction t with
  | zero => exact fun _ h => h
  | succ t ih => exact Set.Subset.trans (domain_anti s b t) ih

theorem domain_properties [NeZero n] (s : ℕ → Fin n → ℝ) (b : ℝ) (t : ℕ) :
    IsCompact (domain s b t) ∧ Convex ℝ (domain s b t) ∧ (domain s b t).Nonempty := by
  classical
  induction t with
  | zero =>
    exact ⟨isCompact_stdSimplex _ _, convex_stdSimplex _ _,
      (Set.nonempty_of_mem (FrontHistory.pure n).property)⟩
  | succ t ih =>
    by_cases h : (raw s (t+1) b).Nonempty
    · rw [domain_eq_of_nonempty h]
      exact ⟨raw_compact .., raw_convex .., h⟩
    · simpa [domain,h] using ih

theorem domain_congr {A B : ℕ → Fin n → ℝ} {t : ℕ} {b : ℝ}
    (h : ∀ i<t, A i = B i) : domain A b t = domain B b t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : raw A (t+1) b = raw B (t+1) b := raw_congr h
    simp only [domain,he,ih (fun i hi => h i (by omega))]

def select (K : Set (Fin n → ℝ)) : Fin n → ℝ := by
  classical
  exact if h : ∃ p ∈ K, ∀ q ∈ K, GapEntropy.entropy p ≤ GapEntropy.entropy q then
    h.choose else fun _ => 0

theorem select_spec {K : Set (Fin n → ℝ)} (hc : IsCompact K) (hn : K.Nonempty) :
    select K ∈ K ∧ ∀ q ∈ K, GapEntropy.entropy (select K) ≤ GapEntropy.entropy q := by
  classical
  have spec := GapEntropy.center_exists hc hn
  simpa only [select,dif_pos spec] using spec.choose_spec

def center [NeZero n] (s : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) : Mix (Fin n) :=
  let d := domain_properties s b t
  ⟨select (domain s b t), domain_sub_simplex s b t (select_spec d.1 d.2.2).1⟩

theorem center_spec [NeZero n] (s : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) :
    (center s t b).val ∈ domain s b t ∧
      ∀ q ∈ domain s b t, GapEntropy.entropy (center s t b).val ≤ GapEntropy.entropy q :=
  select_spec (domain_properties s b t).1 (domain_properties s b t).2.2

theorem feasible_spec [NeZero n] {s : ℕ → Fin n → ℝ} {t : ℕ} {b : ℝ}
    (hn : (raw s t b).Nonempty) :
    (center s t b).val ∈ raw s t b ∧
      ∀ q ∈ raw s t b, GapEntropy.entropy (center s t b).val ≤ GapEntropy.entropy q := by
  simpa only [domain_eq_of_nonempty hn] using center_spec s t b

theorem center_congr [NeZero n] {A B : ℕ → Fin n → ℝ} {t : ℕ} {b : ℝ}
    (h : ∀ i<t, A i = B i) : center A t b = center B t b := by
  apply Subtype.ext
  exact congrArg select (domain_congr h)

def xCenter [NeZero n] (h : FrontHistory.Hist n) (t : ℕ) (hi : ℝ) :=
  center (FrontHistory.Xscores h) t (-hi)

def yCenter [NeZero n] (h : FrontHistory.Hist n) (t : ℕ) (lo : ℝ) :=
  center h.colPay t lo

theorem prefix_centers [NeZero n] {h h' : FrontHistory.Hist n} {t : ℕ}
    (p : FrontHistory.Prefix t h h') (hi lo : ℝ) :
    xCenter h t hi = xCenter h' t hi ∧ yCenter h t lo = yCenter h' t lo := by
  constructor <;> apply center_congr <;> intro j hj
  · funext i; simp [FrontHistory.Xscores,(p j hj).2.2.1]
  · exact (p j hj).2.2.2

#print axioms prefix_centers
end Paper01.GapExecCenter
