import Edge2Escape

/-! Multiset union bound. The hypotheses are finite inequalities only. -/
namespace Edge2
open Finset
noncomputable section
variable {m n d l : ℕ} {s ε π : ℝ}
def diffuse (s : ℝ) (d : ℕ) (B : Board m n) :=
  ∀ y : Vec n, Dist y → (∀ i, Fit s y (B i)) → Spread d y
def spreadError (n m l : ℕ) (ε : ℝ) :=
  ((n+l-1).choose l : ℝ) * Real.exp (-(m:ℝ)*ε/8)

theorem diffusion (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/48) (hπ : Strict π)
    (he : 0 < ε) (small : ε ≤ (1/24)^2 / (1+576*s^2)^d) (hl : 144 ≤ l)
    (hscale : 8 ≤ (l:ℝ)*s^2*ε) (n : ℕ) :
    E (priorLaw m n s π) (fun B => flag (¬diffuse s d B)) ≤ spreadError n m l ε := by
  let T := Sym (Fin n) l
  let event (M : T) (B : Board m n) := flag (Rare s ε d (freq M) B)
  have pt (B : Board m n) : flag (¬diffuse s d B) ≤ ∑ M : T, event M B := by
    by_cases h : diffuse s d B
    · rw [flag_no (not_not.mpr h)]
      exact sum_nonneg fun _ _ => flag_nn _
    have ex : ∃ M : T, Rare s ε d (freq M) B := by
      unfold diffuse at h
      push Not at h
      obtain ⟨y,hy,fit,no⟩ := h
      have ex : ∃ S : Finset (Fin n), S.card ≤ d ∧ 1/2 ≤ ∑ j ∈ S, y j := by
        by_contra! no'
        exact no ⟨hy.2,no'⟩
      obtain ⟨S,hd,mass⟩ := ex
      exact witness hm hs he hl hscale hy B fit hd mass
    obtain ⟨M,good⟩ := ex
    apply le_trans _ (single_le_sum (f:=fun k => event k B)
      (fun _ _ => flag_nn _) (mem_univ M))
    unfold event
    rw [flag_yes good]
    exact flag_le _
  have hp : Dist (priorLaw m n s π) := densityDist hs (by linarith) (fun _ => hπ)
  have upper := hp.mono pt
  rw [E_sum _ univ event] at upper
  refine (upper.trans (sum_le_sum fun M _ => few hs hs' hπ he small (freq M) m)).trans_eq ?_
  unfold spreadError T
  rw [sum_const,card_univ,Sym.card_sym_eq_choose,Fintype.card_fin,nsmul_eq_mul]

#print axioms diffusion
end
end Edge2
