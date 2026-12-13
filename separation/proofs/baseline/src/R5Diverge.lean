import R5Cell

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)


def diverged (ask : RuleB n) (R : ℕ) (L : Fin r) (u : Bool) :=
  pathAt C I W ask R ≠ history ask R (paint (boardAt C I W L u))

theorem difference (ask : RuleB n) (R : ℕ) (L : Fin r) (u : Bool) :
    flag (diverged C I W ask R L u) ≤
      ∑ t : Fin R, ∑ c, flag (crossed C I W ask L u t.val c) := by
  by_cases ne : diverged C I W ask R L u
  · have h : ∃ t : Fin R, ∃ c, crossed C I W ask L u t.val c := by
      by_contra! e;apply ne;apply run_eq_on_simulated_queries
      intro t ht c hc
      by_contra f;exact e ⟨t,ht⟩ c ⟨hc,f⟩
    obtain ⟨t,c,g⟩ := h
    rw [flag_yes ne,←flag_yes g]
    exact (single_le_sum (f:=fun d => flag (crossed C I W ask L u t.val d))
      (fun _ _ => flag_nn _) (mem_univ c)).trans
      (single_le_sum (f:=fun a : Fin R => ∑ d, flag (crossed C I W ask L u a.val d))
      (fun _ _ => sum_nonneg fun _ _ => flag_nn _) (mem_univ t))
  rw [flag_no ne]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _

theorem number_checked (ask : RuleB n) (R : ℕ) :
    ∑ t : Fin R, ∑ c, flag (checkAt C I W ask t.val c) ≤
     (queryCount (pathAt C I W ask R):ℝ) := by
  unfold checkAt pathAt flag
  rw [←sum_fin_batch_lengths,Nat.cast_sum]
  apply sum_le_sum
  intro t _
  let l := ask t (run ask (echo C I W) t)
  let P : Cell n → Prop := fun c => c ∈ l
  let : DecidablePred P := fun _ => Classical.propDecidable _
  change ∑ c, (if P c then (1:ℝ) else 0) ≤ l.length
  rw [←sum_filter]
  have id : univ.filter P = l.toFinset := by ext;simp [P]
  rw [id,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (List.toFinset_card_le l)

theorem capped_error [NeZero n] [NeZero z] (ask : RuleB n) (hR : R<2*r)
    (L : Fin r) (hL : L.val+1=r) (u : Bool) (B : ℕ) :
    avg (fun I W => flag (diverged C I W (capped ask B) R L u)) ≤
       (2*(n:ℝ)⁻¹*(z:ℝ)⁻¹) * B := by
  apply le_trans (avg_le fun I W => difference C I W (capped ask B) R L u)
  have b : avg (fun I W =>
      ∑ t : Fin R, ∑ c, flag (checkAt C I W (capped ask B) t.val c)) ≤ B := by
    rw [←avg_const (n:=n) (z:=z) (r:=r) (B:ℝ)]
    exact avg_le fun I W => (number_checked C I W (capped ask B) R).trans
      (Nat.cast_le.mpr (capped_budget ..))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
  simp only [avg_sum,mul_sum]
  exact sum_le_sum fun t _ => sum_le_sum fun c _ =>
    charge_cell C (capped ask B) L hL u (by omega) c

#print axioms difference
#print axioms capped_error

end
end RoundBudget

