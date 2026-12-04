import CrossMain

/-! A sharper confidence bound for the existing near-linear protocol. The unit
of headroom in its integer sample parameter pays the extra log 2 on each axis. -/
namespace BinaryReduction.DiagonalCoarse
open CrossParameters CrossMain CrossCoins Finset MeasureTheory Paper01.Adaptive
open Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section

private theorem hit_budget_twelve {n : ℕ} (hn : 0<n) (s : ℝ) :
    Real.log ((n ^ k n s * (n+1) : ℕ) : ℝ) - Real.log (1/12 : ℝ)
      ≤ (m n s : ℝ) * ((b n s : ℝ)/n) := by
  apply le_trans _ (CrossBudget.coverage_product hn (T_pos s) (L_pos n s))
  have hc := Nat.le_ceil (Real.log ((n ^ k n s * (n+1) : ℕ) : ℝ) - Real.log (1/6 : ℝ))
  have hlog : Real.log (1/6 : ℝ) = Real.log 2 + Real.log (1/12 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (1/12:ℝ) ≠ 0)]
    norm_num
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  unfold L
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

private theorem success_probability {n k : ℕ} [NeZero n] (R C : CrossHit.Score n k) (b m : ℕ)
    (budget : Real.log (n^k * (n+1) : ℕ) - Real.log (1/12:ℝ) ≤ (m:ℝ)*((b:ℝ)/n))
    (win : Set (Coins n m))
    (sufficient : ∀ r c, r ∉ CrossHit.bad R b m → c ∉ CrossHit.bad C b m → (r,c) ∈ win) :
    (5/6:ℝ) ≤ (law n m).real win := by
  let μ := tapeLaw n m
  let G (D : CrossHit.Score n k) : Set (Tape n m) := (↑(CrossHit.bad D b m) : Set _)ᶜ
  have good (D : CrossHit.Score n k) : 11/12 ≤ μ.real (G D) := by
    have h := CrossHit.bad_probability_le D b m (Nat.pos_of_ne_zero (NeZero.ne n))
      (1/12) (by norm_num) budget
    rw [← tapeLaw_finset] at h
    change 11/12 ≤ (tapeLaw n m).real (↑(CrossHit.bad D b m) : Set _)ᶜ
    rw [measureReal_compl (CrossHit.bad D b m).measurableSet, probReal_univ]
    change (11/12:ℝ) ≤ 1-(tapeLaw n m).real _
    linarith
  have inc : (G R ×ˢ G C) ⊆ win := by
    intro z hz
    exact sufficient z.1 z.2 hz.1 hz.2
  calc
    (5/6:ℝ) ≤ (11/12:ℝ) * (11/12) := by norm_num
    _ ≤ μ.real (G R) * μ.real (G C) :=
      mul_le_mul (good R) (good C) (by norm_num) (measureReal_nonneg)
    _ = (law n m).real (G R ×ˢ G C) := (measureReal_prod_prod ..).symm
    _ ≤ _ := measureReal_mono inc

theorem queryRule_correct (n : ℕ) [NeZero n] (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    ∀ A : Matrix n, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      (∀ z : Seed n s, (trace (queryRule hs) A z).length = 2*⌈1/s⌉₊+3 ∧
        queryCount (trace (queryRule hs) A z) ≤ Q n s) ∧
      (5/6:ℝ) ≤ (CrossCoins.law n (m n s)).real
        {z | Good A s (decoder hs z (trace (queryRule hs) A z))} ∧
      (Q n s : ℝ) ≤ 30000*n*Real.log (2*(n:ℝ))^2 / s^5 := by
  classical
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  let inst : NeZero (m n s) := ⟨(m_pos hn s).ne'⟩
  let hδ := delta_pos hs
  let output := CrossTrimmedRun.report (n:=n) (N_pos s) (delta s)
  let plan (z : Seed n s) := CrossPlan.cells hδ z.1 z.2
  let ans (z : Seed n s) (a : CrossPlan.Oracle n) :=
    output (CrossPlan.stream hδ z.1 z.2 a (N s))
  let ask := @queryRule n _ s hs
  let read := @decoder n _ s hs
  intro A bounds
  let a : CrossPlan.Oracle n := fun p => A p.1 p.2
  have original : CrossPlan.pay a = fun i j => (A i j : ℝ) :=
    CrossPlan.pay_eq a (fun p => bounds p.1 p.2)
  have laws (z : Seed n s) :
      (trace ask A z).length = rounds s ∧ queryCount (trace ask A z) ≤ Q n s ∧
        (((Finset.range (rounds s)).biUnion (plan z a)).card ≤ Q n s →
          read z (trace ask A z) = ans z a) :=
    CrossExplicitCompiler.explicit_run (CrossPlan.causal hδ z.1 z.2 (N s) output)
      0 (Q n s) a
  refine ⟨fun z => ⟨(laws z).1.trans (rounds_eq s), (laws z).2.1⟩, ?_, ?_⟩
  · apply success_probability
      (CrossRun.rowScore (CrossPlan.pay a) (k:=k n s))
      (CrossRun.colScore (CrossPlan.pay a) (k:=k n s)) (b n s) (m n s) (hit_budget_twelve hn s)
    intro r c hr hc
    change Good A s (read (r,c) (trace ask A (r,c)))
    rw [(laws (r,c)).2.2 (CrossGoodCost.good_cost hs r c a hr hc)]
    obtain ⟨hgap, hval⟩ := CrossTrimmedRun.ideal_report_target
      (CrossPlan.pay a) (CrossPlan.pay_range a) hs r c
    change |(ans (r,c) a).value - gameValue (fun i j => (A i j:ℝ))| ≤ s/2 ∧
      fullGap (fun i j => (A i j:ℝ)) (ans (r,c) a).row (ans (r,c) a).col ≤ s
    rw [← original]
    exact ⟨hval,hgap⟩
  · exact query_bound n hn s hs hs1


#print axioms queryRule_correct
end
end BinaryReduction.DiagonalCoarse
