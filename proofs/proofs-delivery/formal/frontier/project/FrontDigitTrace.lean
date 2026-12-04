import FrontWorld
import NearUnion
import AdaptiveTranscript

/-! A capped adaptive trajectory is charged only along its bit-blind run.
All pre-batch keys are taken before the current row and letter are revealed. -/
namespace Paper01.FrontDigitTrace

open Finset Adaptive FrontDigit
open scoped Classical
noncomputable section

variable {h l m : ℕ} {X : Type*}

def rho (l m : ℕ) : ℝ := 1 / (((m^(l+1):ℕ):ℝ)*m)

theorem visible_run (sim : World h l m → ℕ → X → ℚ)
    (vis : ∀ t u, t<u → ∀ w v, key u w = key u v → ∀ x, sim w t x = sim v t x)
    (ask : Rule X ℚ) (u : ℕ) {w v : World h l m} (hw : key u w = key u v) :
    run ask (sim w) u = run ask (sim v) u :=
  run_eq_on_simulated_queries ask _ _ u (fun t ht x _ => vis t u ht w v hw x)

set_option maxHeartbeats 1200000 in
theorem couple (rr : X → Rows h l) (rx : X → Fin (m^(l+1)))
    (letter : X → Option (Digits h l)) (guess : X → Fin (l+1) → Fin m)
    (board : Bool → World h l m → X → ℚ) (sim : World h l m → ℕ → X → ℚ)
    (vis : ∀ t u, t<u → ∀ w v, key u w = key u v → ∀ x, sim w t x = sim v t x)
    (err : ∀ t, t < h*(l+1) → ∀ w x bit, board bit w x ≠ sim w t x →
      ∃ d : Digits h l, letter x = some d ∧ t < roleTime (rr x) ∧ t ≤ digitTime d ∧
        row w (rr x) = rx x ∧ digit w d.1 d.2 = guess x d.2)
    (rounds B : ℕ) (hR : rounds ≤ h*(l+1)) (ask : Rule X ℚ) :
    ∃ bad : Finset (World h l m),
      (bad.card : ℝ) ≤ (Fintype.card (World h l m) : ℝ) * B * rho l m ∧
      ∀ w ∉ bad, ∀ bit, run (capped ask B) (fun _ x => board bit w x) rounds =
        run (capped ask B) (sim w) rounds := by
  classical
  let f := capped ask B
  let batch (t : Fin rounds) (w : World h l m) := f t (run f (sim w) t)
  let hit (t : Fin rounds) (w : World h l m) (x : X) : Prop := ∃ bit, board bit w x ≠ sim w t x
  let K (t : Fin rounds) (w : World h l m) := key t.val w
  let bad := univ.filter (fun w => ∃ t : Fin rounds, ∃ x ∈ batch t w, hit t w x)
  refine ⟨bad, ?_, ?_⟩
  · have hpos : 0 ≤ rho l m := by unfold rho; positivity
    have hv (t : Fin rounds) (w v : World h l m) (same : K t w = K t v) :
        batch t w = batch t v := congrArg (f t) (visible_run sim vis f t same)
    have hc (t : Fin rounds) (u : World h l m) (x : X) :
        ((univ.filter (fun w => K t w = K t u ∧ hit t w x)).card : ℝ) ≤
        (univ.filter (fun w => K t w = K t u)).card * rho l m := by
      by_cases ex : ∃ w, hit t w x
      · obtain ⟨w,bit,hb⟩ := ex
        obtain ⟨d,hd,hr,ht,_,_⟩ := err t (t.isLt.trans_le hR) w x bit hb
        have force (v : World h l m) (hh : hit t v x) :
            row v (rr x) = rx x ∧ digit v d.1 d.2 = guess x d.2 := by
          obtain ⟨bit,hb⟩ := hh
          obtain ⟨e,he,_,_,hw,hdig⟩ := err t (t.isLt.trans_le hR) v x bit hb
          have ee := Option.some.inj (he.symm.trans hd)
          subst e
          exact ⟨hw,hdig⟩
        have H := fixed_cell u (rr x) d hr.le ht (rx x) (guess x d.2) (hit t · x) force
        convert! H using 1
        congr!
      · have empty : (univ.filter fun w => K t w = K t u ∧ hit t w x) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro w hw
          exact ex ⟨w,(Finset.mem_filter.mp hw).2.2⟩
        rw [empty]
        simpa using mul_nonneg (α:=ℝ)
          (Nat.cast_nonneg ((univ.filter fun w => K t w = K t u).card)) hpos
    have hb (w : World h l m) : ∑ t, (batch t w).length ≤ B := by
      unfold batch f
      rw [sum_fin_batch_lengths]
      exact capped_budget ask B (sim w) rounds
    have result := NearUnion.adaptive_union K batch hit (rho l m) B hpos hv
      (fun t u x _ => by
        have h1 := hc t u x
        convert! h1 using 1 <;>
          first | (congr 2; apply Finset.ext; intro w; simp only [mem_filter,mem_univ,true_and])
                | congr!) hb
    dsimp only [bad]
    apply le_trans _ result
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro w hw
    simpa only [mem_filter,mem_univ,true_and] using hw
  · intro w hw bit
    symm
    apply run_eq_on_simulated_queries f (sim w) _ rounds
    intro t ht x hx
    by_contra! hbad
    apply hw
    exact mem_filter.mpr ⟨mem_univ _,⟨⟨t,ht⟩,x,hx,bit,Ne.symm hbad⟩⟩

end
end Paper01.FrontDigitTrace
