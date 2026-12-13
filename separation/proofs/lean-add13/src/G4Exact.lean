import G4ExactTape
import M5Table

/-! Exact feedback as the special case M = -A. A cell is charged only on
its first occurrence. The queried history is compiled with caching, so a
repeat in the online process still contributes to the online history but
does not incur a fresh read in this reduction. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open Paper01.Adaptive Paper01.FirstReadNormalForm Paper01.ValueQueryModel
open Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch BinaryReduction.WholeWindow
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open MeasureTheory Bandit
open scoped Classical
noncomputable section
variable {n b : ℕ}

theorem path_compile (P : PathPlan n b) :
    ∃ (ask : Adaptive.Rule (Cell n) ℚ) (out : Transcript (Cell n) ℚ → Actions n),
    ∀ A : Raw n, let tr := Adaptive.run ask (fun _ => A) b
                 out tr = P.give A ∧ (addresses tr).card = queryCount tr ∧
                 queryCount tr ≤ b := by
  let init := P.give (fun _ => 0)
  have cc := cached_causal P.causal
  refine ⟨queryRule (fun _ => True) (cached P.ask),
    readOutput init (fun _ => True) (cached P.ask) P.give b,?_⟩
  intro A
  refine ⟨compiled_output cc A trivial init, Unified.distinct P.causal A trivial,?_⟩
  rw [compiled_cost cc A trivial]
  apply le_trans (sum_le_sum (s:=range b) (fun j _ => cached_batch_le _ A j))
  rw [sum_congr rfl (fun j hj => P.one A j (mem_range.mp hj))]
  simp

variable [NeZero n] {s : ℝ}

theorem negative_gap (A : MatrixInput n) (p : Actions n) :
    fullGap (fun i j => (A i j:ℝ)) p.1 p.2 ≤ gap (lossInput A) p := by
  let r := fun i => E p.2.val (fun j => (A i j:ℝ))
  let c := fun j => E p.1.val (fun i => (A i j:ℝ))
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_sup' univ_nonempty r
  obtain ⟨j,hj,ej⟩ := exists_mem_eq_inf' univ_nonempty c
  change univ.sup' univ_nonempty r - univ.inf' univ_nonempty c ≤ _
  rw [ei,ej]
  have e : r i - c j = E p.1.val (fun a => lossInput A a j) -
      E p.2.val (lossInput A i) := by
    simp only [r,c,E,lossInput,mul_neg,sum_neg_distrib]
    ring
  rw [e]
  exact sub_le_sub (le_sup' (fun k => E p.1.val (fun a => lossInput A a k)) hj)
    (inf'_le (fun k => E p.2.val (lossInput A k)) hi)

theorem exact_algorithm (π : Strategy n)
    (ok : ∀ A : MatrixInput n, Allowed .binary A →
      2/3 ≤ score π (fun i j => -(A i j : ℝ)) s b []) :
    Limited n .binary .gap s b (b:ℝ) := by
  obtain ⟨Ω,fi,S⟩ := sample π s b
  obtain ⟨μ,plan,hm,e⟩ := S []
  choose ask out run_ok using fun w => path_compile (plan w)
  let m : MeasurableSpace Ω := ⊤
  let sg : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let conv := fun p : Actions n => (lowerModelStrategy p.1,lowerModelStrategy p.2)
  refine ⟨Ω,fi,m,(Bandit.coins hm).toMeasure,inferInstance,sg,ask,fun w h => conv (out w h),?_⟩
  intro A ha
  let B := rawInput A
  refine ⟨fun w => ⟨(run_ok w B).2.1,Nat.cast_le.mpr (run_ok w B).2.2⟩,?_⟩
  let win := {w | Good A s .gap (conv (out w (observe ask b A w)))}
  have prob : (Bandit.coins hm).toMeasure.real win = E μ (win.indicator (fun _ => 1)) := by
    have a : (∫ i, win.indicator (fun _ => (1:ℝ)) i ∂(Bandit.coins hm).toMeasure) =
        (Bandit.coins hm).toMeasure.real win := integral_indicator_one (Set.toFinite win).measurableSet
    rw [←a,PMF.integral_eq_sum]
    simp [Bandit.coins,E,ENNReal.toReal_ofReal,hm.1]
  refine (ok A ha).trans ((e A ha).ge.trans ((E_mono hm ?_).trans_eq prob.symm))
  intro w
  unfold goal
  split
  · rename_i h
    have hw : w ∈ win := by
      change Good A s .gap (conv (out w (Adaptive.run (ask w) (fun _ => B) b)))
      rw [(run_ok w B).1]
      exact (negative_gap A _).trans h
    rw [Set.indicator_of_mem hw]
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) w

open Filter in
theorem exact_lower {s0 : ℝ} (h0 : 0 < s0) (h1 : s0 < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (s : ℝ) (b : ℕ) (π : Strategy n),
      0 < s → s ≤ s0 → (∀ A : MatrixInput n, Allowed .binary A →
        2/3 ≤ score π (fun i j => -(A i j : ℝ)) s b []) →
      c*(n*Thin.paperF n s) ≤ (b:ℝ) := by
  obtain ⟨c,hc,g⟩ := strategies h0 h1
  refine ⟨c,hc,?_⟩
  filter_upwards [g] with n hn
  intro nz s b π hs le p
  exact ((hn .binary s hs le).1 .gap (Or.inl rfl)).1.trans
    (opt_upper sandwich ⟨0,fun _ => positiveBudget⟩ (exact_algorithm π p))

#print axioms path_compile
#print axioms negative_gap
#print axioms exact_algorithm
#print axioms exact_lower
end
end Review.Manuscript.Observed
