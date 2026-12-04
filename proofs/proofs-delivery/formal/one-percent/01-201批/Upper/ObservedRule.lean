import ObservedRange

/-! Original adaptive query protocol, stopped after 2K+1 batches. A readout
may use the measured spread to report an instance-dependent error guarantee.
At one percent the theorem gives a 201-batch promise guarantee. -/
namespace BinaryReduction.ObservedRange

open Finset Paper01.Adaptive CrossMain CrossParameters
noncomputable section

def readout {n : ℕ} [NeZero n] {u : ℝ} (hu : 0<u) (K : ℕ) (z : Seed n u) :
    Transcript (Cell n) ℚ → Certificate n :=
  CrossExplicitCompiler.read 0 (fun a => report (delta u) (CrossPlan.stream (delta_pos hu) z.1 z.2 a K))

def observed {n : ℕ} [NeZero n] {u : ℝ} (hu : 0<u) (K : ℕ) (A : Matrix n) (z : Seed n u) :=
  readout hu K z (run (queryRule hu z) (fun _ p => A p.1 p.2) (2*K+1))

def trueSpread {n : ℕ} [NeZero n] {u : ℝ} (hu : 0<u) (K : ℕ) (A : Matrix n) (z : Seed n u) :=
  spread (CrossPlan.stream (delta_pos hu) z.1 z.2 (fun p => A p.1 p.2) K)

private theorem prefix_card {α : Type*} [DecidableEq α] (sets : ℕ → Finset α)
    {a b : ℕ} (h : a ≤ b) :
    ((range a).biUnion sets).card ≤ ((range b).biUnion sets).card := by
  apply card_le_card
  intro i hi
  obtain ⟨t,ht,hit⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨t,mem_range.mpr ((mem_range.mp ht).trans_le h),hit⟩

theorem certified_prefix {n : ℕ} [NeZero n] {u : ℝ} (hu : 0<u)
    (K : ℕ) (horizon : 2*K+1 ≤ rounds u) (A : Matrix n)
    (bounds : ∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) :
    (∀ z : Seed n u, let tr := run (queryRule hu z) (fun _ p => A p.1 p.2) (2*K+1)
      tr.length = 2*K+1 ∧ queryCount tr ≤ Q n u) ∧
    (2/3:ℝ) ≤ (CrossCoins.law n (m n u)).real {z | let c := observed hu K A z
      c.phaseSpread = trueSpread hu K A z ∧
      Good A ((1+c.phaseSpread)/(K+1) + 2*delta u) c.answer} := by
  classical
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  let inst : NeZero (m n u) := ⟨(m_pos hn u).ne'⟩
  let hδ := delta_pos hu
  let a : CrossPlan.Oracle n := fun p => A p.1 p.2
  let plan (z : Seed n u) := CrossPlan.cells hδ z.1 z.2
  let ans (z : Seed n u) (v : CrossPlan.Oracle n) :=
    report (delta u) (CrossPlan.stream hδ z.1 z.2 v K)
  let tr (z : Seed n u) := run (queryRule hu z) (fun _ => a) (2*K+1)
  have original : CrossPlan.pay a = fun i j => (A i j : ℝ) :=
    CrossPlan.pay_eq a (fun p => bounds p.1 p.2)
  have laws (z : Seed n u) :
      (tr z).length = 2*K+1 ∧ queryCount (tr z) ≤ Q n u ∧
        (((range (2*K+1)).biUnion (plan z a)).card ≤ Q n u →
           observed hu K A z = ans z a) :=
    CrossExplicitCompiler.explicit_run (CrossPlan.causal hδ z.1 z.2 K (report (delta u))) 0 (Q n u) a
  refine ⟨fun z => ⟨(laws z).1,(laws z).2.1⟩, ?_⟩
  apply CrossCoins.success_probability
    (CrossRun.rowScore (CrossPlan.pay a) (k:=k n u))
    (CrossRun.colScore (CrossPlan.pay a) (k:=k n u)) (b n u) (m n u) (hit_budget hn u)
  intro r c hr hc
  have cost := (prefix_card (plan (r,c) a) horizon).trans
    (CrossGoodCost.good_cost hu r c a hr hc)
  change (observed hu K A (r,c)).phaseSpread = _ ∧ Good A _ _
  rw [(laws (r,c)).2.2 cost]
  refine ⟨rfl, ?_⟩
  obtain ⟨hgap,hval⟩ := sound (N:=K) a hδ r c
  unfold Good
  rw [← original]
  exact ⟨hval,hgap⟩

theorem promise_prefix {n : ℕ} [NeZero n] {u : ℝ} (hu : 0<u)
    (K : ℕ) (horizon : 2*K+1 ≤ rounds u) (A : Matrix n)
    (bounds : ∀ i j, A i j ∈ Set.Icc (0:ℚ) 1)
    (s c : ℝ) (rangePromise : ∀ z : Seed n u, trueSpread hu K A z ≤ c)
    (sufficient : (1+c)/(K+1) + 2*delta u ≤ s) :
    (2/3:ℝ) ≤ (CrossCoins.law n (m n u)).real
      {z | Good A s (observed hu K A z).answer} := by
  apply (certified_prefix hu K horizon A bounds).2.trans
  refine MeasureTheory.measureReal_mono ?_
  intro z hz
  obtain ⟨exactSpread, val, gap⟩ := hz
  have rnd : (observed hu K A z).phaseSpread ≤ c := exactSpread.trans_le (rangePromise z)
  have hw : (1+(observed hu K A z).phaseSpread)/(K+1) + 2*delta u ≤ s := by
    apply le_trans _ sufficient
    gcongr
  exact ⟨val.trans (by linarith),gap.trans hw⟩

def aux : ℝ := 1/200
theorem aux_pos : 0<aux := by norm_num [aux]

/-- For arbitrary-rank rational inputs, a spread at most 1/200 suffices for
one percent at batch 201. The second part is unconditional as a simultaneous
probabilistic statement about the readout. The third part is the input promise
version, whose premise inspects local subgame values only. -/
theorem one_percent {n : ℕ} [NeZero n] (A : Matrix n)
    (bounds : ∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) :
    (∀ z : Seed n aux, let tr := run (queryRule aux_pos z) (fun _ p => A p.1 p.2) 201
      tr.length = 201 ∧ queryCount tr ≤ Q n aux) ∧
    (2/3:ℝ) ≤ (CrossCoins.law n (m n aux)).real {z | let c := observed aux_pos 100 A z
      c.phaseSpread = trueSpread aux_pos 100 A z ∧
      (c.phaseSpread ≤ 1/200 → Good A (1/100) c.answer)} ∧
    ((∀ z : Seed n aux, trueSpread aux_pos 100 A z ≤ 1/200) →
      (2/3:ℝ) ≤ (CrossCoins.law n (m n aux)).real
        {z | Good A (1/100) (observed aux_pos 100 A z).answer}) := by
  have horizon : 2*100+1 ≤ rounds aux := by norm_num [rounds,N,aux]
  have cap : (1+(1/200:ℝ))/((100:ℝ)+1)+2*delta aux ≤ 1/100 := by norm_num [delta,aux]
  obtain ⟨cost, prob⟩ := certified_prefix aux_pos 100 horizon A bounds
  refine ⟨cost, prob.trans (MeasureTheory.measureReal_mono ?_),fun h =>
    promise_prefix aux_pos 100 horizon A bounds _ _ h cap⟩
  intro z hz
  obtain ⟨exactSpread,val,gap⟩ := hz
  refine ⟨exactSpread,fun hc => ?_⟩
  have hw : (1+(observed aux_pos 100 A z).phaseSpread)/((100:ℝ)+1) + 2*delta aux ≤ 1/100 := by
    apply le_trans _ cap
    gcongr
  exact ⟨val.trans (by push_cast at val ⊢; linarith), (by push_cast at gap ⊢; exact gap.trans hw)⟩

theorem near_linear : Paper01.NearModel.NearLinear (fun n => (Q n aux : ℝ)) :=
  nearlinear_budget aux aux_pos (by norm_num [aux])

#print axioms certified_prefix
#print axioms promise_prefix
#print axioms one_percent
#print axioms near_linear
end
end BinaryReduction.ObservedRange
