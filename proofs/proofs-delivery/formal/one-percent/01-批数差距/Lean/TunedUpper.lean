import CrossMain
import CrossNearLinear

/-! Stop the real query rule after a chosen number of local phases.
The positive slack between the requested accuracy and 1/K pays the local
compression error. Choosing its auxiliary precision before n holds the
query bound to n times a squared logarithm. -/
namespace BinaryReduction.TunedUpper

open Finset Paper01.Adaptive Paper01.Upper.IntervalSolver
open CrossParameters CrossMain
noncomputable section

def aux (K : ℕ) (s : ℝ) : ℝ := min (min 1 (1/(K:ℝ))) (s - 1/(K:ℝ))

theorem aux_pos {K : ℕ} {s : ℝ} (hK : 0 < K) (slack : 1/(K:ℝ) < s) :
    0 < aux K s := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  exact lt_min (lt_min zero_lt_one (by positivity)) (sub_pos.mpr slack)

theorem aux_le_one (K : ℕ) (s : ℝ) : aux K s ≤ 1 :=
  (min_le_left ..).trans (min_le_left ..)

private theorem prefix_length {K : ℕ} {s : ℝ} (hK : 0 < K) (slack : 1/(K:ℝ) < s) :
    2*K+1 ≤ rounds (aux K s) := by
  let u := aux K s
  have hu : 0 < u := aux_pos hK slack
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have h1 : u ≤ 1/(K:ℝ) := (min_le_left ..).trans (min_le_right ..)
  have h2 : (K:ℝ) ≤ 1/u := (le_div_iff₀ hu).mpr (by linarith [(le_div_iff₀ hk).mp h1])
  have h3 : (K:ℝ) ≤ (⌈1/u⌉₊ : ℝ) := h2.trans (Nat.le_ceil _)
  have h4 : K ≤ ⌈1/u⌉₊ := by exact_mod_cast h3
  change 2*K+1 ≤ 2*(⌈1/u⌉₊+1)+1
  omega

private theorem feasible_width {K : ℕ} {s : ℝ} (hK : 0 < K) (slack : 1/(K:ℝ) < s) :
    1/(K:ℝ) + 2*delta (aux K s) ≤ s := by
  let u := aux K s
  have hu : 0 < u := aux_pos hK slack
  have hp : 0 < 2*(1+u) := by linarith
  have e : delta u ≤ u/2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have h1 : u ≤ s-1/(K:ℝ) := min_le_right ..
  change 1/(K:ℝ) + 2*delta u ≤ s
  linarith

private theorem prefix_card {α : Type*} [DecidableEq α] (sets : ℕ → Finset α)
    {a b : ℕ} (h : a ≤ b) :
    ((range a).biUnion sets).card ≤ ((range b).biUnion sets).card := by
  apply card_le_card
  intro i hi
  obtain ⟨t,ht,hit⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨t,mem_range.mpr ((mem_range.mp ht).trans_le h),hit⟩

/-- On every bounded rational matrix the shortened original-model rule and
its decoder deliver both tasks on a common success event. The paid-query cap
holds on every tape, even outside the success event. -/
theorem complete (n : ℕ) [NeZero n] (K : ℕ) (hK : 0<K) (s : ℝ) (slack : 1/(K:ℝ)<s) :
    let u := aux K s
    ∃ (ask : Seed n u → Rule (Cell n) ℚ)
      (read : Seed n u → Transcript (Cell n) ℚ → CrossTrimmedRun.Report n),
    ∀ A : Matrix n, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      (∀ z : Seed n u, let tr := run (ask z) (fun _ p => A p.1 p.2) (2*K+1)
        tr.length = 2*K+1 ∧ queryCount tr ≤ Q n u) ∧
      (2/3:ℝ) ≤ (CrossCoins.law n (m n u)).real
        {z | Good A s (read z (run (ask z) (fun _ p => A p.1 p.2) (2*K+1)))} := by
  classical
  let u := aux K s
  have hu : 0 < u := aux_pos hK slack
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let inst : NeZero (m n u) := ⟨(m_pos hn u).ne'⟩
  let hδ := delta_pos hu
  let output := CrossTrimmedRun.report (n:=n) hK (delta u)
  let plan (z : Seed n u) := CrossPlan.cells hδ z.1 z.2
  let ans (z : Seed n u) (a : CrossPlan.Oracle n) :=
    output (CrossPlan.stream hδ z.1 z.2 a K)
  let ask := @queryRule n _ u hu
  let read (z : Seed n u) := CrossExplicitCompiler.read 0 (ans z)
  refine ⟨ask, read, ?_⟩
  intro A bounds
  let a : CrossPlan.Oracle n := fun p => A p.1 p.2
  let tr (z : Seed n u) := run (ask z) (fun _ => a) (2*K+1)
  have original : CrossPlan.pay a = fun i j => (A i j : ℝ) :=
    CrossPlan.pay_eq a (fun p => bounds p.1 p.2)
  have laws (z : Seed n u) :
      (tr z).length = 2*K+1 ∧ queryCount (tr z) ≤ Q n u ∧
        (((range (2*K+1)).biUnion (plan z a)).card ≤ Q n u →
           read z (tr z) = ans z a) :=
    CrossExplicitCompiler.explicit_run (CrossPlan.causal hδ z.1 z.2 K output) 0 (Q n u) a
  refine ⟨fun z => ⟨(laws z).1,(laws z).2.1⟩, ?_⟩
  apply CrossCoins.success_probability
    (CrossRun.rowScore (CrossPlan.pay a) (k:=k n u))
    (CrossRun.colScore (CrossPlan.pay a) (k:=k n u)) (b n u) (m n u) (hit_budget hn u)
  intro r c hr hc
  have cost := (prefix_card (plan (r,c) a) (prefix_length hK slack)).trans
    (CrossGoodCost.good_cost hu r c a hr hc)
  change Good A s (read (r,c) (tr (r,c)))
  rw [(laws (r,c)).2.2 cost]
  obtain ⟨gap, val⟩ := CrossTrimmedRun.ideal_report_sound
    (CrossPlan.pay a) (CrossPlan.pay_range a) hδ hK r c
  change |(ans (r,c) a).value - gameValue (fun i j => (A i j:ℝ))| ≤ s/2 ∧
    fullGap (fun i j => (A i j:ℝ)) (ans (r,c) a).row (ans (r,c) a).col ≤ s
  rw [← original]
  have width : 1/(K:ℝ) + 2*delta u ≤ s := feasible_width hK slack
  exact ⟨val.trans (by linarith), gap.trans width⟩

theorem near_linear {K : ℕ} {s : ℝ} (hK : 0 < K) (slack : 1/(K:ℝ) < s) :
    Paper01.NearModel.NearLinear (fun n => (Q n (aux K s) : ℝ)) :=
  nearlinear_budget _ (aux_pos hK slack) (aux_le_one K s)

#print axioms complete
#print axioms near_linear
end
end BinaryReduction.TunedUpper
