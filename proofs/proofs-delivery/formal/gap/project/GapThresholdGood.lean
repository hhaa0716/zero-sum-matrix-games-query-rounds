import GapThresholdCoverTree

namespace Paper01.GapThresholdGood
noncomputable section
open Finset GapNoiseTree GapNoiseCoupled GapThresholdCoverTree
open scoped Classical
variable {κ : Type*} [Fintype κ]

/-- Combine a history-dependent one-step covering estimate with the
terminal empirical cut bound, and retain the actual accepted leaves. -/
theorem acceptance (P : Kernel κ) (C : List κ → κ → Prop) (amount : List κ → ℝ)
    (G : List κ → Prop) (T : ℕ) (lam cut tol dc dn : ℝ) (hla : 0 < lam)
    (cover : ∀ r, ∑ a, P.w r a * miss (C r a) ≤ dc)
    (noise : mean P (fun h => if cut ≤ lam * amount h then 1 else 0) T [] ≤ dn)
    (num : cut ≤ lam*tol)
    (valid : ∀ r : List κ, r.length = T → allGood C r → amount r ≤ tol → G r) :
    1 - ((T:ℝ)*dc + dn) ≤ mean P (fun r => if G r then 1 else 0) T [] := by
  classical
  let F := allGood C
  let N (r : List κ) := amount r ≤ tol
  have hc := failure P C dc cover T
  have hn : mean P (fun r => miss (N r)) T [] ≤ dn := by
    refine (mean_mono_length P _ _ T [] ?_).trans noise
    intro r _
    by_cases good : N r
    · simp only [miss, if_pos good]
      split <;> norm_num
    · have bad := num.trans (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge good)) hla.le)
      simp only [miss, if_neg good, if_pos bad, le_refl]
  have comb := with_terminal_event P C N T _ _ hc hn
  have pt (h : List κ) : (if F h ∧ N h then (1:ℝ) else 0) +
      miss (F h ∧ N h) = 1 := by by_cases hs : F h ∧ N h <;> simp [hs,miss]
  have id := mean_add P (fun h => if F h ∧ N h then 1 else 0)
    (fun h => miss (F h ∧ N h)) T []
  simp only [pt,mean_one] at id
  change mean P (fun h => miss (F h ∧ N h)) T [] ≤ _ at comb
  apply le_trans _ (mean_mono_length P (fun h => if F h ∧ N h then 1 else 0) _ T [] ?_)
  · linarith
  · intro r hr
    by_cases both : F r ∧ N r
    · have cert := valid r (by simpa using hr) both.1 both.2
      simp [both,cert]
    · simp only [if_neg both]
      split <;> norm_num

#print axioms acceptance
end
end Paper01.GapThresholdGood
