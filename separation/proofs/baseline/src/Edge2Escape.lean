import Edge2Few
import Edge2Sample

/-! Empirical frequencies with a heavy set and only a few exceptions exist
deterministically whenever a fitted strategy violates the spread property. -/
namespace Edge2
open Finset
noncomputable section
variable {n m l d : ℕ} {s ε : ℝ} {y : Vec n}
theorem massEq (S : Finset (Fin n)) (y : Vec n) :
    E y (fun j => flag (j ∈ S)) = ∑ j ∈ S, y j := by
  simp [E,flag]

theorem lowMass (hl : 0 < l) (hy : Dist y)
    {S : Finset (Fin n)} (hS : 1/2 ≤ ∑ j ∈ S, y j) :
    E (iid l y) (fun z => flag (∑ j ∈ S, freq (bag z) j < 1/3)) ≤ 36/l := by
  let f (j : Fin n) := flag (j ∈ S)
  have h := cheb hy hl (δ:=1/6) (by norm_num) f (fun _ => ⟨flag_nn _,flag_le _⟩)
  have point (z : Fin l → Fin n) : flag (∑ j ∈ S, freq (bag z) j < 1/3) ≤
      flag (1/6 ≤ |avg l f z - E y f|) := by
    rw [← empirical]
    unfold f
    rw [massEq,massEq]
    by_cases e : ∑ j ∈ S, freq (bag z) j < 1/3
    · have h0 : 1/6 ≤ |∑ j ∈ S, freq (bag z) j - ∑ j ∈ S, y j| := by
        exact le_trans (by linarith) (neg_le_abs _)
      rw [flag_yes e,flag_yes h0]
    · rw [flag_no e];exact flag_nn _
  exact ((iidDist l hy).mono point).trans (h.trans_eq (by ring))

theorem excessMean (hl : 0 < l) (hy : Dist y) {x : Row n}
    (hs : 0 < s) (hx : Fit s y x) :
    E (iid l y) (fun z => excess s (freq (bag z)) x) ≤ 1/(l*s^2) := by
  let f (j : Fin n) := bit (x j)
  have hf (j : Fin n) : 0 ≤ f j ∧ f j ≤ 1 := by unfold f bit;split <;> norm_num
  apply le_trans _ (cheb hy hl hs f hf)
  apply (iidDist l hy).mono
  intro z
  rw [← empirical]
  change flag (1/2+3*s < pay (freq (bag z)) x) ≤
    flag (s ≤ |pay (freq (bag z)) x - pay y x|)
  by_cases e : 1/2+3*s < pay (freq (bag z)) x
  · have h0 : s ≤ |pay (freq (bag z)) x - pay y x| :=
      le_trans (by linarith [(abs_le.mp hx).2]) (le_abs_self _)
    rw [flag_yes e,flag_yes h0]
  rw [flag_no e];exact flag_nn _

theorem witness (hm : 0 < m) (hs : 0 < s) (he : 0 < ε) (hl : 144 ≤ l)
    (hscale : 8 ≤ (l:ℝ)*s^2*ε) (hy : Dist y) (B : Board m n)
    (fit : ∀ i, Fit s y (B i)) {S : Finset (Fin n)}
    (hd : S.card ≤ d) (mass : 1/2 ≤ ∑ j ∈ S, y j) :
    ∃ M : Sym (Fin n) l, Rare s ε d (freq M) B := by
  have hL : 0 < l := by omega
  have hL' : 144 ≤ (l:ℝ) := by exact_mod_cast hl
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let W := iid l y
  let cost (z : Fin l → Fin n) := countExcess s (freq (bag z)) B
  let penalty (z : Fin l → Fin n) := flag (∑ j ∈ S, freq (bag z) j < 1/3)
  have exp1 : E W cost ≤ (m:ℝ)*(ε/8) := by
    unfold cost countExcess
    rw [E_sum W univ (fun i z => excess s (freq (bag z)) (B i))]
    have le : 1/((l:ℝ)*s^2) ≤ ε/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    apply le_trans (sum_le_sum (fun i _ => (excessMean hL hy hs (fit i)).trans le))
    simp [nsmul_eq_mul]
  have exp2 : E W penalty ≤ 1/4 :=
    (lowMass hL hy mass).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  by_contra! no
  have pt (z : Fin l → Fin n) : (m:ℝ)*ε/2 ≤ cost z + (m*ε/2)*penalty z := by
    by_cases e : ∑ j ∈ S, freq (bag z) j < 1/3
    · have hn : 0 ≤ cost z := sum_nonneg (fun _ _ => flag_nn _)
      unfold penalty
      rw [flag_yes e,mul_one]
      linarith
    · have h : heavy d (freq (bag z)) := ⟨(empiricalDist hL z).2,S,hd,le_of_not_gt e⟩
      have hc : (m:ℝ)*ε/2 ≤ cost z := le_of_not_gt (fun bad => no _ ⟨h,bad⟩)
      unfold penalty
      rw [flag_no e,mul_zero,add_zero]
      exact hc
  have wd : Dist W := iidDist l hy
  have contra := wd.mono pt
  rw [wd.const,E_add,E_scale] at contra
  nlinarith only [contra,exp1,mul_le_mul_of_nonneg_left exp2 (show 0 ≤ (m:ℝ)*ε/2 by positivity),
    mul_pos hm' he]

#print axioms witness
end
end Edge2
