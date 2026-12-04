import CrossMain
import CrossNearLinear

/-! Compile any deterministic decoder of the restricted phase values, using
the same capped paper-01 query rule as the general cross algorithm. -/
namespace BinaryReduction.GridStreamCompiler

open Finset Paper01.Adaptive Paper01.Upper.IntervalSolver CrossParameters CrossMain
noncomputable section

theorem horizon {K : ℕ} (hK : 0<K) {u : ℝ} (hu : 0<u) (hk : u≤1/(K:ℝ)) :
    2*K+1 ≤ rounds u := by
  have hR : (0:ℝ)<K := by exact_mod_cast hK
  have h1 : (K:ℝ) ≤ 1/u :=
    (le_div_iff₀ hu).mpr (by linarith [(le_div_iff₀ hR).mp hk])
  have h2 : (K:ℝ) ≤ (⌈1/u⌉₊:ℝ) := h1.trans (Nat.le_ceil _)
  have h3 : K ≤ ⌈1/u⌉₊ := by exact_mod_cast h2
  change 2*K+1 ≤ 2*(⌈1/u⌉₊+1)+1
  omega

private theorem card_prefix {α : Type*} [DecidableEq α] (sets : ℕ → Finset α)
    {x y : ℕ} (h : x≤y) :
    ((range x).biUnion sets).card ≤ ((range y).biUnion sets).card := by
  apply card_le_card
  intro i hi
  obtain ⟨t,ht,hit⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨t,mem_range.mpr ((mem_range.mp ht).trans_le h),hit⟩

def read {n K : ℕ} [NeZero n] {u : ℝ} (hu : 0<u)
    (report : (Fin (K+1) → ℝ) → ℝ) (z : Seed n u) : Transcript (Cell n) ℚ → ℝ :=
  CrossExplicitCompiler.read 0 (fun a => report (fun t => (CrossPlan.stream
    (delta_pos hu) z.1 z.2 a K t).w))

theorem compiled {n K : ℕ} [NeZero n] (hK : 0<K) {u : ℝ} (hu : 0<u)
    (hk : u≤1/(K:ℝ)) (report : (Fin (K+1) → ℝ) → ℝ) (A : Matrix n) (ok : ℝ → Prop)
    (sound : ∀ r c : Fin (m n u) → Fin n,
      ok (report (fun t => (CrossPlan.stream (delta_pos hu) r c (fun p => A p.1 p.2) K t).w))) :
    (∀ z : Seed n u, let tr := run (queryRule hu z) (fun _ p => A p.1 p.2) (2*K+1)
      tr.length=2*K+1 ∧ queryCount tr≤Q n u) ∧
    (2/3:ℝ) ≤ (CrossCoins.law n (m n u)).real
      {z | ok (read hu report z (run (queryRule hu z) (fun _ p => A p.1 p.2) (2*K+1)))} := by
  classical
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  let hδ := delta_pos hu
  let a : CrossPlan.Oracle n := fun p => A p.1 p.2
  let plan (z : Seed n u) := CrossPlan.cells hδ z.1 z.2
  let output (ps : Fin (K+1) → CrossHistory.Phase (Fin n) (Fin n)) := report (fun t => (ps t).w)
  let ans (z : Seed n u) (a' : CrossPlan.Oracle n) := output (CrossPlan.stream hδ z.1 z.2 a' K)
  let tr (z : Seed n u) := run (queryRule hu z) (fun _ => a) (2*K+1)
  have laws (z : Seed n u) : (tr z).length = 2*K+1 ∧ queryCount (tr z) ≤ Q n u ∧
      (((range (2*K+1)).biUnion (plan z a)).card ≤ Q n u →
        read hu report z (tr z) = ans z a) :=
    CrossExplicitCompiler.explicit_run (CrossPlan.causal hδ z.1 z.2 K output) 0 (Q n u) a
  refine ⟨fun z => ⟨(laws z).1,(laws z).2.1⟩, ?_⟩
  apply CrossCoins.success_probability
    (CrossRun.rowScore (CrossPlan.pay a) (k:=k n u))
    (CrossRun.colScore (CrossPlan.pay a) (k:=k n u)) (b n u) (m n u) (hit_budget hn u)
  intro r c hr hc
  have cost := (card_prefix (plan (r,c) a) (horizon hK hu hk)).trans
    (CrossGoodCost.good_cost hu r c a hr hc)
  change ok (read hu report (r,c) (tr (r,c)))
  rw [(laws (r,c)).2.2 cost]
  exact sound r c

#print axioms compiled
end
end BinaryReduction.GridStreamCompiler
