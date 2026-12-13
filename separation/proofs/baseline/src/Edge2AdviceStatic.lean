import Edge2AdviceNumber
import Edge2AdviceGroups
namespace Edge2.Advice
open Finset
open Real (exp log)
noncomputable section
variable {m N n l k r : ℕ} {s p : ℝ}
theorem hullZero (hs : 0 < s) (hs' : s ≤ 1/32) (hπ : Strict π)
    (hk : 0 < k) (m n : ℕ) :
    E (priorLaw m n s π) (fun B => flag (failed 0 B)) ≤ hullError m n k s π := by
  apply mixBound hs hs' hπ hk (Real.sqrt_nonneg _)
  intro H hH
  apply Real.le_sqrt_of_sq_le
  have t := transfer (fairDist m n) (changeBoard s H) (failed 0)
  rw [secondBoard] at t
  apply t.trans
  exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ (by nlinarith [sq_nonneg s])) hH)
    (fairBound le_rfl m n) ((fairDist m n).nn fun _ => flag_nn _) (by positivity)


theorem fullBlocks [NeZero r] [NeZero l] (hs : 0 < s) (hs' : s ≤ 1/32)
    (hp : Strict p) (hk : 0 < k) {f : Fin r × Fin l → Fin N} (hf : Function.Injective f)
    (h : 2*s*r ≤ 1) (m : ℕ) :
    E (priorLaw m N s p) (fun B => flag (¬Feasible (mask f) s B)) ≤
      (r:ℝ)*(2*m*exp (-(l:ℝ)*s^2/(16*drift s^k))) + m*p/k := by
  apply mixBound hs hs' hp hk (by positivity)
  intro H hH
  let F := fun g (B : Board m N) => flag (failed s (block (fun j => f (g,j)) B))
  have e (B : Board m N) : flag (¬Feasible (mask f) s B) ≤ ∑ g, F g B := by
    by_cases a : BadGroup f s B
    · obtain ⟨g,hg⟩ := a
      apply le_trans _ (single_le_sum (f:=fun i => F i B)
        (fun i _ => flag_nn _) (mem_univ g))
      unfold F
      rw [flag_yes hg]
      exact flag_le _
    rw [flag_no (not_not.mpr (witness hf h a))]
    exact sum_nonneg (fun _ _ => flag_nn _)
  have le := (givenDist hs hs' H N).mono e
  rw [E_sum _ univ F] at le
  have each (g : Fin r) :
      E (given N s H) (F g) ≤ 2*m*exp (-(l:ℝ)*s^2/(16*drift s^k)) := by
    have ig : Function.Injective (fun j => f (g,j)) :=
      fun _ _ eq => congrArg Prod.snd (hf eq)
    exact blockBad hs hs' (NeZero.pos _) hH ig
  apply (le.trans (sum_le_sum (fun g _ => each g))).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
theorem geometry (hn : 0 < N) (hl : (10:ℝ)^20 ≤ log N)
    (hm : (m:ℝ) ≤ N/4) (hs : 0 < s) (hs' : s ≤ 1/48)
    (hk : 0 < k) (hks : (k:ℝ)^2*s^2 ≤ log N)
    (hp : Strict p) (hp' : (m:ℝ)*p/k ≤ 1/100) :
    ∃ (r : ℕ) (M : Mask r N) (t : ℝ), 0 < r ∧ r ≤ N ∧ 0 ≤ t ∧ Limited M s ∧
      E (priorLaw m N s p) (fun B => flag (¬Feasible M t B)) ≤ 1/20 := by
  have hN : 1000000 ≤ (N:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show 0<(N:ℝ) by positivity)]
  by_cases h : 32768*s^2*k ≤ 1
  · let M : Mask 1 N := fun _ _ => false
    refine ⟨1,M,0,by norm_num,hn,le_rfl,?_,?_⟩
    · intro j
      have h0 : 0 ≤ 3*s := by positivity
      simpa [M,bit] using h0
    have e (B : Board m N) : ¬Feasible M 0 B ↔ failed 0 B := by
      simp [Feasible,failed,omitMass,M,E,bit]
    simp only [e]
    exact (hullZero hs (by linarith) hp hk m N).trans (hullSmall hN hm hp' h)
  have big := lt_of_not_ge h
  obtain ⟨r,l,hr,rn,hl',hrl,sr,rs,nl⟩ := pick hs hs' hl hks big
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero l := ⟨hl'.ne'⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r × Fin l) ≤ Fintype.card (Fin N) by simpa)
  refine ⟨r,mask f,s,hr,rn,hs.le,maskLe f sr,?_⟩
  have b := fullBlocks hs (by linarith) hp hk f.injective rs m
  linarith only [b,hp',groupTiny hN hl hm hs hs' hks big rn nl]
#print axioms geometry
#print axioms fullBlocks
end
end Edge2.Advice