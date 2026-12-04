import ObservedStop

/-! The choice between 201 and 203 is made on the common first201 of the
same query rule. A positive early stop is error-free; the per-input joint
accuracy guarantee for the complete procedure is at least two thirds. -/
namespace BinaryReduction.ObservedRange

open Finset Paper01.Adaptive CrossMain CrossParameters
noncomputable section

def accept {n : ℕ} [NeZero n] (z : Seed n aux) (tr : Transcript (Cell n) ℚ) : Prop :=
  followed aux_pos z tr = true ∧ (readout aux_pos 100 z tr).phaseSpread ≤ 301/40200

def first201 {n : ℕ} [NeZero n] (A : Matrix n) (z : Seed n aux) :=
  run (queryRule aux_pos z) (fun _ p => A p.1 p.2) 201

open scoped Classical in
def stoppingTime {n : ℕ} [NeZero n] (z : Seed n aux) (tr201 : Transcript (Cell n) ℚ) : ℕ :=
  if accept z tr201 then 201 else 203

def lastRead {n : ℕ} [NeZero n] (z : Seed n aux) :
    Transcript (Cell n) ℚ → CrossTrimmedRun.Report n :=
  CrossExplicitCompiler.read 0 (fun a => CrossTrimmedRun.report (N:=101) (by decide) (delta aux)
    (CrossPlan.stream (delta_pos aux_pos) z.1 z.2 a 101))

def decode {n : ℕ} [NeZero n] (z : Seed n aux) (tr : Transcript (Cell n) ℚ) :=
  if tr.length = 201 then (readout aux_pos 100 z tr).answer else lastRead z tr

def stopped {n : ℕ} [NeZero n] (A : Matrix n) (z : Seed n aux) :=
  run (queryRule aux_pos z) (fun _ p => A p.1 p.2) (stoppingTime z (first201 A z))

theorem early_iff {n : ℕ} [NeZero n] (A : Matrix n) (z : Seed n aux) :
    (stopped A z).length = 201 ↔ accept z (first201 A z) := by
  classical
  simp only [stopped, run_length, stoppingTime]
  split <;> simp_all

theorem end_to_end {n : ℕ} [NeZero n] (A : Matrix n)
    (bounds : ∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) :
    (∀ z : Seed n aux, let tr := stopped A z
      (tr.length = 201 ∨ tr.length = 203) ∧ queryCount tr ≤ Q n aux) ∧
    (∀ z : Seed n aux, (stopped A z).length = 201 →
      Good A (1/100) (decode z (stopped A z))) ∧
    (2/3:ℝ) ≤ (CrossCoins.law n (m n aux)).real
      {z | Good A (1/100) (decode z (stopped A z))} := by
  classical
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  let inst : NeZero (m n aux) := ⟨(m_pos hn aux).ne'⟩
  let hδ := delta_pos aux_pos
  let a : CrossPlan.Oracle n := fun p => A p.1 p.2
  have original : CrossPlan.pay a = fun i j => (A i j : ℝ) :=
    CrossPlan.pay_eq a (fun p => bounds p.1 p.2)
  have short (z : Seed n aux) (pass : accept z (first201 A z)) :
      stopped A z = first201 A z := by
    unfold stopped stoppingTime
    rw [if_pos pass]
    rfl
  have ok (z : Seed n aux) (len : (stopped A z).length = 201) :
      Good A (1/100) (decode z (stopped A z)) := by
    have pass := (early_iff A z).mp len
    rw [decode, if_pos len, short z pass]
    obtain ⟨_,val,gap⟩ := followed_sound aux_pos 100 A bounds z pass.1
    have hs : (observed aux_pos 100 A z).phaseSpread ≤ 301/40200 := pass.2
    have hw : (1+(observed aux_pos 100 A z).phaseSpread)/((100:ℝ)+1) + 2*delta aux ≤ 1/100 := by
      calc _ ≤ (1+(301/40200:ℝ))/((100:ℝ)+1) + 2*delta aux := by gcongr
           _ ≤ _ := by norm_num [delta,aux]
    exact ⟨val.trans (by push_cast at val ⊢; linarith), (by push_cast at gap ⊢; exact gap.trans hw)⟩
  refine ⟨fun z => ⟨?_,capped_budget _ _ _ _⟩,ok,?_⟩
  · simp only [stopped,run_length,stoppingTime]
    split <;> simp
  apply CrossCoins.success_probability
    (CrossRun.rowScore (CrossPlan.pay a) (k:=k n aux))
    (CrossRun.colScore (CrossPlan.pay a) (k:=k n aux)) (b n aux) (m n aux) (hit_budget hn aux)
  intro r c hr hc
  change Good A (1/100) (decode (r,c) (stopped A (r,c)))
  by_cases pass : accept (r,c) (first201 A (r,c))
  · exact ok _ ((early_iff A (r,c)).mpr pass)
  have len : (stopped A (r,c)).length = 203 := by simp [stopped,stoppingTime,pass,run_length]
  have path : stopped A (r,c) = run (queryRule aux_pos (r,c)) (fun _ => a) 203 := by
    simp [stopped,stoppingTime,pass,a]
  have kept : ((range 203).biUnion (CrossPlan.cells hδ r c a)).card ≤ Q n aux := by
    apply le_trans _ (CrossGoodCost.good_cost aux_pos r c a hr hc)
    apply card_le_card
    intro x hx
    obtain ⟨t,ht,v⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨t, mem_range.mpr ((mem_range.mp ht).trans_le
      (by norm_num [rounds,N,aux] : 203 ≤ rounds aux)),v⟩
  let answer := CrossTrimmedRun.report (n:=n) (N:=101) (by decide) (delta aux)
  have out := (CrossExplicitCompiler.explicit_run (CrossPlan.causal hδ r c 101 answer)
    0 (Q n aux) a).2.2 kept
  rw [decode, if_neg (by omega : (stopped A (r,c)).length ≠ 201), path]
  change Good A (1/100) (lastRead (r,c) _)
  rw [show lastRead (r,c) (run (queryRule aux_pos (r,c)) (fun _ => a) 203) =
        answer (CrossPlan.stream hδ r c a 101) from out]
  obtain ⟨hgap,hval⟩ := CrossTrimmedRun.ideal_report_sound (N:=101)
    (CrossPlan.pay a) (CrossPlan.pay_range a) hδ (by decide) r c
  have fine : 1/(101:ℝ)+2*delta aux ≤ 1/100 := by norm_num [delta,aux]
  unfold Good
  rw [← original]
  exact ⟨hval.trans (by push_cast at hval ⊢; linarith),hgap.trans fine⟩

#print axioms early_iff
#print axioms end_to_end
end
end BinaryReduction.ObservedRange
