import DegreeOneCounting
import DegreeOneHard
import DegreeOneCompiled

/-! Section 9. A single batch forces quadratic expected entry cost for each of
ordinary search or value estimation separately. Two batches suffice jointly. -/
namespace Paper01.Upper.DegreeOneOptimal
open MeasureTheory HiddenPath.Search HiddenPath.RoundBound
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Paper01.SearchQueryModel
open DegreeOneCounting DegreeOneHard SparseMatching

private theorem miss {Ω : Type*} {n : ℕ} (ask : Ω → Rule (Cell n) ℚ) {B : ℕ}
    (hB : B≤1) (w : Ω) (z : Cell n) (missed : z ∉ positions ask B w) :
    observe ask B (matrix true z.1 z.2) w = observe ask B (matrix false z.1 z.2) w := by
  apply miss_eq ask hB w
  intro p hp
  apply off
  intro heq
  change p = z at heq
  exact missed (heq ▸ hp)

universe u

theorem value_bound {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {B : ℕ} {s : ℝ} {q : ℕ → ℝ} (hB : B≤1) (hs : s<1/4)
    (family : ValueFamily μ 1 B s q) (n : ℕ) (hn : 0<n) : (n:ℝ)^2/3 ≤ q n := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ask,out,perf⟩ := family n hn
  let A (u : Bool × Cell n) := matrix u.1 u.2.1 u.2.2
  let event (u : Bool × Cell n) : Set (Ω n) := {w | |out w (observe ask B (A u) w) -
    IntervalSolver.gameValue (fun i j => (A u i j:ℝ))| ≤ s}
  have perf' (u : Bool × Cell n) : Performance (μ n) ask B (A u) (q n) (event u) :=
    perf (A u) ⟨promise u.1 u.2.1 u.2.2⟩
  let cost (w : Ω n) : ℝ := (positions ask B w).length
  have ce (u : Bool × Cell n) :
      (fun w => (queryCount (observe ask B (A u) w):ℝ)) = cost := by
    funext w; simp [cost, cost_eq ask hB]
  let base : Bool × Cell n := (false,0,0)
  have h := average (μ n) event (fun u => (perf' u).mwin) (fun u => (perf' u).win)
    cost (ce base ▸ (perf' base).icost) (ce base ▸ (perf' base).cost) (base := (n:ℝ)^2) (by
      intro w
      apply value_count _ (fun u => w ∈ event u)
      intro z hz g₀ g₁
      change |out w (observe ask B (matrix false z.1 z.2) w) - _| ≤ s at g₀
      change |out w (observe ask B (matrix true z.1 z.2) w) - _| ≤ s at g₁
      dsimp [A] at g₀ g₁
      rw [value] at g₀ g₁
      rw [miss ask hB w z hz] at g₁
      simp [target] at g₀ g₁
      linarith [(abs_le.mp g₀).1,(abs_le.mp g₁).2])
  simp [Fintype.card_prod, pow_two] at h ⊢
  nlinarith

theorem search_bound {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {B : ℕ} {s : ℝ} {q : ℕ → ℝ} (hB : B≤1) (hs : s<1/4)
    (family : SearchFamily μ 1 B s q) (n : ℕ) (hn : 0<n) :
    (2/3:ℝ)*(n:ℝ)^2 ≤ (n:ℝ)/(1-4*s) + q n := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ask,row,col,perf⟩ := family n hn
  let A (z : Cell n) := matrix true z.1 z.2
  let event (z : Cell n) : Set (Ω n) := {w | OrdinaryNash (fun i j => (A z i j:ℝ))
    (row w (observe ask B (A z) w)) (col w (observe ask B (A z) w)) s}
  have perf' (z : Cell n) : Performance (μ n) ask B (A z) (q n) (event z) :=
    perf (A z) ⟨promise true z.1 z.2⟩
  let cost (w : Ω n) : ℝ := (positions ask B w).length
  have ce (z : Cell n) :
      (fun w => (queryCount (observe ask B (A z) w):ℝ)) = cost := by
    funext w; simp [cost, cost_eq ask hB]
  let base : Cell n := (0,0)
  have h := average (μ n) event (fun z => (perf' z).mwin) (fun z => (perf' z).win)
    cost (ce base ▸ (perf' base).icost) (ce base ▸ (perf' base).cost) (base := (n:ℝ)/(1-4*s)) (by
      intro w
      apply search_count _ (fun z => w ∈ event z)
        (fun i => col w (observe ask B (matrix false i 0) w)) (by linarith)
      intro z hz good
      have g := heavy z.1 z.2 _ _ s good
      change _ ≤ (col w (observe ask B (matrix true z.1 z.2) w)).weight z.2 at g
      rw [miss ask hB w z hz, base_independent z.1 z.2 0] at g
      exact g)
  simpa [Fintype.card_prod, pow_two] using h

theorem single_batch_quadratic {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {B : ℕ} {s : ℝ} {q : ℕ → ℝ} (hB : B≤1) (hs : s<1/4)
    (family : SearchFamily μ 1 B s q ∨ ValueFamily μ 1 B s q) : AtLeastQuadratic q := by
  rcases family with search | val
  · have ht : 0 < 1-4*s := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (3/(1-4*s))
    refine ⟨1/3, by positivity, N+1, ?_⟩
    intro n hn
    have pos : 0<n := by omega
    have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
    have hn3 : 3/(1-4*s) ≤ (n:ℝ) := hN.le.trans hNn
    have hinv : 1/(1-4*s) ≤ (n:ℝ)/3 := by linarith [show 3/(1-4*s)=3*(1/(1-4*s)) by ring]
    have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ (n:ℝ) by positivity)
    have hs0 := search_bound μ hB hs search n pos
    nlinarith [show (n:ℝ)/(1-4*s) = (n:ℝ)*(1/(1-4*s)) by ring]
  · exact ⟨1/3,by positivity,1,fun n hn => by linarith [value_bound μ hB hs val n hn]⟩

/-- The original rational matrix class of hidden degree one attains two
batches, while any subquadratic randomized family for either task needs two. -/
theorem exactly_two (s : ℝ) (hs : 0<s) (hs1 : s<1/4) :
    (∀ (n : ℕ) (_ : NeZero n),
      ∃ (ask : Rule (Cell n) ℚ) (read : Transcript (Cell n) ℚ → DegreeOne.Solution n),
      ∀ A : MatrixInput n, let tr := run ask (fun _ p => A p.1 p.2) 2
        queryCount tr ≤ (8+2*⌈4/s⌉₊)*n ∧
        (Nonempty (Baseline.RealSparse A 1) →
          IntervalSolver.fullGap (fun i j => (A i j:ℝ)) (read tr).row (read tr).col ≤ s ∧
          |(read tr).estimate-IntervalSolver.gameValue (fun i j => (A i j:ℝ))| ≤ s/2)) ∧
    (∀ {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
      (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
      (B : ℕ) (q : ℕ → ℝ), Subquadratic q →
      (SearchFamily μ 1 B s q ∨ ValueFamily μ 1 B s q) → 2 ≤ B) := by
  constructor
  · intro n inst
    let _ : NeZero n := inst
    obtain ⟨ask,read,H⟩ := DegreeOne.compiled_degree_one (n:=n) s hs
    refine ⟨ask,read,fun A => ?_⟩
    have h := H (fun p => A p.1 p.2)
    exact ⟨h.1,fun ha => ⟨(h.2 ha).1,(h.2 ha).2.trans (DegreeOne.value_error_scale hs)⟩⟩
  · intro Ω m μ prob B q hq family
    by_contra! hB
    exact incompatible hq (single_batch_quadratic μ (by omega) hs1 family)

#print axioms value_bound
#print axioms search_bound
#print axioms single_batch_quadratic
#print axioms exactly_two
end Paper01.Upper.DegreeOneOptimal

