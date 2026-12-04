import ObservedRule

/-! A no-error positive early-stop check on any actual private-coin tape.
The Boolean check replays requested batch lengths on the observed history
to exclude any genuinely skipped request. -/
namespace BinaryReduction.ObservedRange

open Finset Paper01.Adaptive CrossMain CrossParameters
noncomputable section

private theorem follows_capped_eq {C E : Type} (ask : Rule C E) (B : ℕ)
    (a : ℕ → C → E) (t : ℕ)
    (ok : follows ask (run (capped ask B) a t) = true) :
    run (capped ask B) a t = run ask a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let h := run (capped ask B) a t
    have len : h.length = t := run_length .. 
    change (follows ask h && decide (((capped ask B t h).map _).length =
      (ask h.length h).length)) = true at ok
    have both := Bool.and_eq_true_iff.mp ok
    have sameLen : (capped ask B t h).length = (ask t h).length := by
      simpa [len] using of_decide_eq_true both.2
    have same : capped ask B t h = ask t h := by
      by_cases affordable : follows ask h = true ∧ (ask t h).length + queryCount h ≤ B
      · exact if_pos affordable
      · rw [show capped ask B t h = [] from if_neg affordable] at sameLen ⊢
        exact (List.length_eq_zero_iff.mp sameLen.symm).symm
    have prev : h = run ask a t := ih both.1
    change ((capped ask B t h).map _) :: h = ((ask t (run ask a t)).map _) :: run ask a t
    rw [same,prev]

def followed {n : ℕ} [NeZero n] {u : ℝ} (hu : 0<u) (z : Seed n u)
    (tr : Transcript (Cell n) ℚ) : Bool :=
  follows (CrossExplicitCompiler.raw 0 (CrossPlan.cells (delta_pos hu) z.1 z.2)) tr

theorem followed_sound {n : ℕ} [NeZero n] {u : ℝ} (hu : 0<u)
    (K : ℕ) (A : Matrix n) (bounds : ∀ i j, A i j ∈ Set.Icc (0:ℚ) 1)
    (z : Seed n u)
    (check : followed hu z (run (queryRule hu z) (fun _ p => A p.1 p.2) (2*K+1)) = true) :
    let c := observed hu K A z
    c.phaseSpread = trueSpread hu K A z ∧
      Good A ((1+c.phaseSpread)/(K+1) + 2*delta u) c.answer := by
  classical
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  let inst : NeZero (m n u) := ⟨(m_pos hn u).ne'⟩
  let hδ := delta_pos hu
  let a : CrossPlan.Oracle n := fun p => A p.1 p.2
  let cells := CrossPlan.cells hδ z.1 z.2
  let ask := CrossExplicitCompiler.raw 0 cells
  let t := 2*K+1
  let tr := run (queryRule hu z) (fun _ => a) t
  let B := max (((range t).biUnion (cells a)).card) (queryCount (run ask (fun _ => a) t))
  have e₁ : tr = run ask (fun _ => a) t := follows_capped_eq ask (Q n u) _ t check
  have e₂ : run (CrossExplicitCompiler.rule 0 cells B) (fun _ => a) t = run ask (fun _ => a) t :=
    capped_run_eq_when_affordable ask B _ t (le_max_right ..)
  have cf := CrossExplicitCompiler.explicit_run (CrossPlan.causal hδ z.1 z.2 K (report (delta u))) 0 B a
  have out : observed hu K A z = report (delta u) (CrossPlan.stream hδ z.1 z.2 a K) := by
    change readout hu K z tr = _
    rw [e₁, ← e₂]
    exact cf.2.2 (le_max_left ..)
  change (observed hu K A z).phaseSpread = _ ∧ Good A _ _
  rw [out]
  refine ⟨rfl,?_⟩
  have original : CrossPlan.pay a = fun i j => (A i j : ℝ) :=
    CrossPlan.pay_eq a (fun p => bounds p.1 p.2)
  obtain ⟨hgap,hval⟩ := sound (N:=K) a hδ z.1 z.2
  unfold Good
  rw [← original]
  exact ⟨hval,hgap⟩

/-- A passing check on a concrete 201-batch transcript proves both
the requested inequalities on this tape. -/
theorem stop_201 {n : ℕ} [NeZero n] (A : Matrix n) (bounds : ∀ i j, A i j ∈ Set.Icc (0:ℚ) 1)
    (z : Seed n aux) :
    let tr := run (queryRule aux_pos z) (fun _ p => A p.1 p.2) 201
    let c := readout aux_pos 100 z tr
    followed aux_pos z tr = true → c.phaseSpread ≤ 1/200 → Good A (1/100) c.answer := by
  dsimp only
  intro ok hs
  obtain ⟨_,val,gap⟩ := followed_sound aux_pos 100 A bounds z ok
  change (observed aux_pos 100 A z).phaseSpread ≤ 1/200 at hs
  have hw : (1+(observed aux_pos 100 A z).phaseSpread)/((100:ℝ)+1) + 2*delta aux ≤ 1/100 := by
    calc _ ≤ (1+(1/200:ℝ))/((100:ℝ)+1) + 2*delta aux := by gcongr
         _ ≤ _ := by norm_num [delta,aux]
  exact ⟨val.trans (by push_cast at val ⊢; linarith), (by push_cast at gap ⊢; exact gap.trans hw)⟩

#print axioms followed_sound
#print axioms stop_201
end
end BinaryReduction.ObservedRange
