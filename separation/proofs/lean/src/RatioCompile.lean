import RatioSuccess
import B6Caps

/-! Realizing the direct algorithm. The compiler sees the two sampled labels
    only through a causal schedule. It requests their row and column in
    the same batch, caches all previous answers and decodes the two lists. -/
namespace Review.Manuscript.Direct
open Batch2 Finset Bandit Complexity MeasureTheory BinaryReduction.WholeWindow
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.Upper.IntervalSolver Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open scoped Classical
noncomputable section
variable {n T J : ℕ} [NeZero n] [NeZero T] {s : ℝ} {Ω : Type} [Fintype Ω]

def schedule (r c : Raw n → Fin T → Fin n) (A : Raw n) (j : ℕ) : List (Cell n) :=
  if hj : j < T then
    (List.finRange n).map (fun k => (r A ⟨j,hj⟩,k)) ++
    (List.finRange n).map (fun k => (k,c A ⟨j,hj⟩))
  else []

def result (J : ℕ) (r c : Raw n → Fin T → Fin n) (A : Raw n) :=
  cert (realGame (board (grid J A))) (r A) (c A)

def PrefixRule (r c : Raw n → Fin T → Fin n) : Prop :=
  ∀ A B (t : Fin T),
    (∀ u : Fin T, u < t →
      (∀ j, A (r A u,j) = B (r A u,j)) ∧ (∀ i, A (i,c A u) = B (i,c A u))) →
    r A t = r B t ∧ c A t = c B t

omit [NeZero n] [NeZero T] in
theorem seen_lines {r c : Raw n → Fin T → Fin n} {A B : Raw n} {j : ℕ}
    (h : agree (schedule r c) A B j) (u : Fin T) (hu : u.val < j) :
    (∀ k, A (r A u,k) = B (r A u,k)) ∧ (∀ k, A (k,c A u) = B (k,c A u)) := by
  constructor
  · intro k
    apply h u.val hu
    simp [schedule,u.isLt]
  · intro k
    apply h u.val hu
    simp [schedule,u.isLt]

theorem causal_lines (J : ℕ) {r c : Raw n → Fin T → Fin n} (h : PrefixRule r c) :
    Causal (fun _ => True) (schedule r c) (result J r c) T := by
  constructor
  · intro A B _ _ j hj eq
    obtain ⟨hr,hc⟩ := h A B ⟨j,hj⟩ (fun u hu => seen_lines eq u hu)
    simp only [schedule,dif_pos hj,hr,hc]
  · intro A B _ _ eq
    have lab (t : Fin T) := h A B t (fun u _ => seen_lines eq u u.isLt)
    have hr : r A = r B := funext fun t => (lab t).1
    have hc : c A = c B := funext fun t => (lab t).2
    have hv : rows (realGame (board (grid J A))) (c A) =
        rows (realGame (board (grid J B))) (c A) := by
      funext t i
      simp only [rows,realGame,board,grid,(seen_lines eq t t.isLt).2 i]
    have hw : cols (realGame (board (grid J A))) (r A) =
        cols (realGame (board (grid J B))) (r A) := by
      funext t j
      simp only [cols,realGame,board,grid,(seen_lines eq t t.isLt).1 j]
    unfold result cert
    rw [hv,hw,hr,hc]

theorem realize_lines (J : ℕ) {r c : Raw n → Fin T → Fin n} (h : PrefixRule r c) :
    ∃ (ask : Rule (Cell n) ℚ) (out : Transcript (Cell n) ℚ → State (Fin n) (Fin n)),
    ∀ A : Raw n, let tr := run ask (fun _ => A) T
                 out tr = result J r c A ∧ (addresses tr).card = queryCount tr ∧
                 queryCount tr ≤ min (n^2) (2*n*T) := by
  let p := schedule r c
  let val := result J r c
  let init := val (fun _ => 0)
  have a := causal_lines J h
  have cc := cached_causal a
  refine ⟨queryRule (fun _ => True) (cached p),readOutput init (fun _ => True) (cached p) val T,?_⟩
  intro A
  refine ⟨compiled_output cc A trivial init, Unified.distinct a A trivial,?_⟩
  dsimp only [p]
  rw [compiled_cost cc A trivial]
  apply le_min
  · rw [cached_count]
    exact (card_le_univ _).trans (by simp [Cell,pow_two])
  · apply le_trans (sum_le_sum (s:=range T) (fun j _ => cached_batch_le _ A j))
    have len (j) (hj : j ∈ range T) : (schedule r c A j).length = 2*n := by
      simp [schedule,mem_range.mp hj,two_mul]
    rw [sum_congr rfl len]
    simp [Nat.mul_comm]

theorem chance_pass [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Ω → ℝ} (hm : Prob μ) (S : Set Ω) (f : Ω → ℝ) (hf : 3/4 ≤ E μ f)
    (hs : ∀ w, f w ≤ S.indicator (fun _ => (1:ℝ)) w) :
    3/4 ≤ (Bandit.coins hm).toMeasure.real S := by
  have a : (∫ i, S.indicator (fun _ => (1:ℝ)) i ∂(Bandit.coins hm).toMeasure) =
      (Bandit.coins hm).toMeasure.real S := integral_indicator_one (Set.toFinite S).measurableSet
  have b : (Bandit.coins hm).toMeasure.real S = E μ (S.indicator (fun _ => 1)) := by
    rw [← a]
    simp [PMF.integral_eq_sum,Bandit.coins,E,ENNReal.toReal_ofReal,hm.1]
  exact hf.trans ((E_mono hm hs).trans_eq b.symm)

theorem compile (D : InputClass) {μ : Ω → ℝ} (hm : Prob μ)
    (r c : Ω → Raw n → Fin T → Fin n)
    (next : ∀ w A B (t : Fin T), (∀ u : Fin T, u < t →
      (∀ j, A (r w A u,j) = B (r w A u,j)) ∧ (∀ i, A (i,c w A u) = B (i,c w A u))) →
      r w A t = r w B t ∧ c w A t = c w B t)
    (ok : ∀ A : Raw n, (∀ p, A p ∈ Set.Icc (0:ℚ) 1) →
      3/4 ≤ E μ (fun w => pass (realGame A) s (cert (realGame (board (grid J A))) (r w A) (c w A)))) :
    Exact n D s T (↑(min (n^2) (2*n*T))) := by
  choose ask out run_ok using (fun w => realize_lines J (r:=r w) (c:=c w) (next w))
  let m : MeasurableSpace Ω := ⊤
  let sg : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  refine ⟨Ω,inferInstance,m,(Bandit.coins hm).toMeasure,inferInstance,sg,ask,
    fun w tr => pack .both (out w tr),?_⟩
  intro A hA
  let B : Raw n := fun p => A p.1 p.2
  refine ⟨fun w => ⟨(run_ok w B).2.1,Nat.cast_le.mpr (run_ok w B).2.2⟩,?_⟩
  apply chance_pass hm _ _ (ok B (fun _ => allowed_bounded hA _ _))
  intro w
  let tr := run (ask w) (fun _ => B) T
  unfold pass
  split
  · rename_i b
    have win : Good A s .both (pack .both (out w tr)) := by
      rw [show out w tr = result J (r w) (c w) B from (run_ok w B).1]
      exact packGood .both A _ b
    unfold Set.indicator
    split
    · exact le_rfl
    · rename_i bad
      exact (bad win).elim
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) w

#print axioms compile
end
end Review.Manuscript.Direct
